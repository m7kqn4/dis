"use strict";
const $ = id => document.getElementById(id);
const EPS = 1e-9;
let currentSolution = null;

function fmt(n, digits=4) {
  if (Math.abs(n) < EPS) n = 0;
  if (Math.abs(n-1) < EPS) n = 1;
  return Number(n.toFixed(digits)).toString().replace('.', ',');
}
const vec = a => "(" + a.map(x => fmt(x)).join("; ") + ")";

function readMatrix() {
  const ids = ["a11","a12","a13","a21","a22","a23"];
  if (ids.some(id => $(id).value.trim() === "")) throw new Error("Заполните все шесть элементов матрицы.");
  const n = ids.map(id => Number($(id).value));
  if (n.some(x => !Number.isFinite(x))) throw new Error("В матрице должны быть корректные числа.");
  return [n.slice(0,3), n.slice(3,6)];
}

function intersections(lines) {
  const xs = [0,1];
  for (let i=0; i<lines.length; i++) for (let j=i+1; j<lines.length; j++) {
    const d = lines[i].slope - lines[j].slope;
    if (Math.abs(d) < EPS) continue;
    const x = (lines[j].intercept-lines[i].intercept)/d;
    if (x >= -EPS && x <= 1+EPS) xs.push(Math.max(0, Math.min(1,x)));
  }
  return [...new Set(xs.map(x => Number(x.toFixed(12))))];
}
const valuesAt = (lines,x) => lines.map(l => l.slope*x+l.intercept);

// Метод 1: исходная матрица A (2x3). Максимизируем нижнюю огибающую.
function solveOriginal(A) {
  const lines = [0,1,2].map(j => ({
    slope: A[0][j]-A[1][j], intercept: A[1][j], name: `V${j+1}`
  }));
  let x1 = 0, value = -Infinity;
  for (const t of intersections(lines)) {
    const candidate = Math.min(...valuesAt(lines,t));
    if (candidate > value+EPS) { x1=t; value=candidate; }
  }
  return {lines, x1, x:[x1,1-x1], value};
}

// Метод 2: транспонированная матрица A^T (3x2).
// Минимизируем верхнюю огибающую; переменная графика — y1.
function solveTransposed(A) {
  const T = [0,1,2].map(j => [A[0][j], A[1][j]]);
  const lines = T.map((row,j) => ({
    slope: row[0]-row[1], intercept: row[1], name: `U${j+1}`
  }));
  let y1 = 0, value = Infinity;
  for (const t of intersections(lines)) {
    const candidate = Math.max(...valuesAt(lines,t));
    if (candidate < value-EPS) { y1=t; value=candidate; }
  }
  return {T, lines, y1, y:[y1,1-y1], value};
}

function solve2(a,b,d,e,c,f) {
  const det=a*e-b*d;
  if (Math.abs(det)<EPS) return null;
  return [(c*e-b*f)/det, (a*f-c*d)/det];
}

// Общий перебор вершин для стратегии игрока с тремя чистыми стратегиями.
// В исходной игре это y: A·y ≤ v. В игре Aᵀ это x: A·x ≥ v.
// matrix всегда имеет размер 3×2; strategy — вероятности трёх чистых стратегий.
function recoverThreeStrategy(matrix, threshold, relation) {
  const rowCount = matrix.length;
  const colCount = matrix[0].length;
  if (rowCount !== 3) throw new Error("Для восстановления стратегии требуется три чистые стратегии.");

  // p1>=0, p2>=0, p1+p2<=1; p3=1-p1-p2.
  const C = [
    {a:-1,b:0,c:0},
    {a:0,b:-1,c:0},
    {a:1,b:1,c:1}
  ];
  for (let k=0; k<colCount; k++) {
    const b0=matrix[0][k], b1=matrix[1][k], b2=matrix[2][k];
    if (relation === "le") {
      // b0*p1+b1*p2+b2*p3 <= threshold
      C.push({a:b0-b2, b:b1-b2, c:threshold-b2});
    } else {
      // b0*p1+b1*p2+b2*p3 >= threshold; multiply by -1.
      C.push({a:b2-b0, b:b2-b1, c:b2-threshold});
    }
  }

  const candidates=[];
  for (let i=0;i<C.length;i++) for (let j=i+1;j<C.length;j++) {
    const p=solve2(C[i].a,C[i].b,C[j].a,C[j].b,C[i].c,C[j].c);
    if (!p) continue;
    const [p1,p2]=p, raw=[p1,p2,1-p1-p2];
    if (raw.some(z=>z < -1e-7)) continue;
    const strategy=raw.map(z=>Math.abs(z)<1e-8?0:z);
    const payoffs=Array.from({length:colCount},(_,k)=>
      matrix.reduce((sum,row,i)=>sum+row[k]*strategy[i],0));
    const feasible=relation === "le"
      ? payoffs.every(z=>z<=threshold+1e-7)
      : payoffs.every(z=>z>=threshold-1e-7);
    if (feasible) candidates.push({strategy,payoffs});
  }
  if (!candidates.length) throw new Error("Не удалось восстановить оптимальную трёхкомпонентную стратегию. Проверьте матрицу и точность вычислений.");
  candidates.sort((a,b)=>{
    const count=a.strategy.filter(z=>z>1e-7).length-b.strategy.filter(z=>z>1e-7).length;
    if (count) return count;
    return a.strategy[0]-b.strategy[0] || a.strategy[1]-b.strategy[1];
  });
  return candidates[0];
}

function verifyOriginal(A,x,y,v) {
  const rowPayoffs=A.map(row=>row.reduce((s,a,j)=>s+a*y[j],0));
  const colPayoffs=[0,1,2].map(j=>A[0][j]*x[0]+A[1][j]*x[1]);
  const tol=2e-6;
  const success=Math.abs(x[0]+x[1]-1)<tol && x.every(z=>z>=-tol) &&
    Math.abs(y.reduce((s,z)=>s+z,0)-1)<tol && y.every(z=>z>=-tol) &&
    rowPayoffs.every(z=>z<=v+tol) && colPayoffs.every(z=>z>=v-tol);
  return {rowPayoffs,colPayoffs,success};
}

function verifyTransposed(T,x,y,v) {
  const rowPayoffs=T.map(row=>row.reduce((sum,a,j)=>sum+a*y[j],0));
  const colPayoffs=[0,1].map(j=>T.reduce((sum,row,i)=>sum+row[j]*x[i],0));
  const tol=2e-6;
  const success=Math.abs(x.reduce((sum,z)=>sum+z,0)-1)<tol && x.every(z=>z>=-tol) &&
    Math.abs(y.reduce((sum,z)=>sum+z,0)-1)<tol && y.every(z=>z>=-tol) &&
    rowPayoffs.every(z=>z<=v+tol) && colPayoffs.every(z=>z>=v-tol);
  return {rowPayoffs,colPayoffs,success};
}

function solveGame(A) {
  // Метод 1: исходная матрица A (2x3).
  const original=solveOriginal(A);
  const transposedA=[0,1,2].map(j=>[A[0][j],A[1][j]]);
  const yOriginal=recoverThreeStrategy(transposedA,original.value,"le");
  const checkOriginal=verifyOriginal(A,original.x,yOriginal.strategy,original.value);
  if (!checkOriginal.success) throw new Error("Проверка решения исходной матрицы не пройдена.");
  const methodOriginal={x:original.x,y:yOriginal.strategy,value:original.value,check:checkOriginal};

  // Метод 2: транспонированная матрица A^T (3x2), решаем как отдельную игру.
  const transposed=solveTransposed(A);
  const xTransposed=recoverThreeStrategy(transposed.T,transposed.value,"ge");
  const checkTransposed=verifyTransposed(transposed.T,xTransposed.strategy,transposed.y,transposed.value);
  if (!checkTransposed.success) throw new Error("Проверка решения транспонированной матрицы не пройдена.");
  const methodTransposed={x:xTransposed.strategy,y:transposed.y,value:transposed.value,check:checkTransposed};

  return {A,original,transposed,methodOriginal,methodTransposed};
}

function drawChart(canvasId,lines,mode,optimal,value,valueSymbol="v",variableSymbol="x") {
  const canvas=$(canvasId), width=Math.max(270,canvas.clientWidth||440), height=300;
  const dpr=window.devicePixelRatio||1;
  canvas.width=Math.round(width*dpr); canvas.height=Math.round(height*dpr);
  const ctx=canvas.getContext("2d"); ctx.setTransform(dpr,0,0,dpr,0,0);
  const p={l:54,r:16,t:18,b:43}, pw=width-p.l-p.r, ph=height-p.t-p.b;
  const all=[]; lines.forEach(l=>all.push(l.intercept,l.slope+l.intercept)); all.push(value);
  let min=Math.min(...all),max=Math.max(...all);
  if(max-min<1e-8){min-=1;max+=1;}
  const pad=(max-min)*.14; min-=pad; max+=pad;
  const tickStep=Math.max(1,Math.ceil((max-min)/4));
  min=Math.floor(min/tickStep)*tickStep;
  max=Math.ceil(max/tickStep)*tickStep;
  if(max===min) max=min+tickStep;
  const yTicks=[];
  for(let z=min;z<=max+EPS;z+=tickStep) yTicks.push(z);
  const X=x=>p.l+x*pw, Y=y=>p.t+(max-y)/(max-min)*ph;
  const colors=["#438fbd","#65ad9d","#9a86c5"];
  ctx.clearRect(0,0,width,height);

  // Сетка и деления: каждая подпись стоит точно на своей горизонтальной линии.
  ctx.strokeStyle="#e8f0f5"; ctx.lineWidth=1;
  yTicks.forEach(z=>{
    const yy=Y(z);
    ctx.beginPath(); ctx.moveTo(p.l,yy); ctx.lineTo(width-p.r,yy); ctx.stroke();
    ctx.strokeStyle="#8295a3"; ctx.beginPath(); ctx.moveTo(p.l-4,yy); ctx.lineTo(p.l,yy); ctx.stroke();
    ctx.strokeStyle="#e8f0f5";
  });
  for(let i=0;i<=4;i++){
    const xx=X(i/4);
    ctx.beginPath(); ctx.moveTo(xx,p.t); ctx.lineTo(xx,height-p.b); ctx.stroke();
  }
  // Оси и деления X.
  ctx.strokeStyle="#8ca1af"; ctx.lineWidth=1.2;
  ctx.beginPath(); ctx.moveTo(p.l,p.t); ctx.lineTo(p.l,height-p.b); ctx.lineTo(width-p.r,height-p.b); ctx.stroke();
  ctx.fillStyle="#647d8d"; ctx.font="11px Arial"; ctx.textAlign="right";
  yTicks.forEach(z=>ctx.fillText(String(z),p.l-8,Y(z)+4));
  ctx.textAlign="center";
  for(let i=0;i<=4;i++){
    const xx=X(i/4);
    ctx.strokeStyle="#8295a3"; ctx.beginPath(); ctx.moveTo(xx,height-p.b); ctx.lineTo(xx,height-p.b+4); ctx.stroke();
    ctx.fillStyle="#647d8d"; ctx.fillText(fmt(i/4,2),xx,height-22);
  }

  // Три функции.
  lines.forEach((l,i)=>{
    ctx.beginPath(); ctx.strokeStyle=colors[i]; ctx.lineWidth=2;
    ctx.moveTo(X(0),Y(l.intercept)); ctx.lineTo(X(1),Y(l.slope+l.intercept)); ctx.stroke();
    const t=.78; ctx.fillStyle=colors[i]; ctx.font="12px Arial"; ctx.textAlign="left";
    ctx.fillText(`${mode==="lower"?"V":"U"}${i+1}`,X(t)+5,Y(l.slope*t+l.intercept)-6);
  });

  // Огибающая и точка оптимума.
  ctx.beginPath(); ctx.strokeStyle="#244e6a"; ctx.lineWidth=3.5;
  for(let i=0;i<=300;i++){
    const t=i/300, vv=valuesAt(lines,t);
    const env=mode==="lower"?Math.min(...vv):Math.max(...vv);
    if(i===0) ctx.moveTo(X(t),Y(env)); else ctx.lineTo(X(t),Y(env));
  }
  ctx.stroke();

  // Горизонталь оптимального значения до оси Y и специальное деление v.
  const yOpt=Y(value), xOpt=X(optimal);
  ctx.save(); ctx.setLineDash([5,4]); ctx.strokeStyle="#7ca9c4"; ctx.lineWidth=1.3;
  ctx.beginPath(); ctx.moveTo(xOpt,yOpt); ctx.lineTo(p.l,yOpt); ctx.stroke();
  ctx.beginPath(); ctx.moveTo(xOpt,yOpt); ctx.lineTo(xOpt,height-p.b); ctx.stroke();
  ctx.restore();
  ctx.fillStyle="#244e6a"; ctx.beginPath(); ctx.arc(xOpt,yOpt,5,0,Math.PI*2); ctx.fill();
  ctx.fillStyle="#244e6a"; ctx.beginPath(); ctx.arc(p.l,yOpt,3,0,Math.PI*2); ctx.fill();
  ctx.strokeStyle="#244e6a"; ctx.lineWidth=1.5;
  ctx.beginPath(); ctx.moveTo(p.l-5,yOpt); ctx.lineTo(p.l+5,yOpt); ctx.stroke();
  ctx.fillStyle="#244e6a"; ctx.font="bold 11px Arial"; ctx.textAlign="left";
  ctx.fillText(`${valueSymbol} = ${fmt(value)}`,p.l+8,yOpt-7);
  ctx.textAlign="center"; ctx.fillText(`${variableSymbol}₁ = ${fmt(optimal)}`,xOpt,height-p.b+16);
  ctx.fillStyle="#8295a3"; ctx.font="11px Arial";
  ctx.fillText(`Вероятность ${variableSymbol}₁`,p.l+pw/2,height-3);
}

function ensureDynamicStyles(){
  if($("dynamicMethodStyles")) return;
  const style=document.createElement("style"); style.id="dynamicMethodStyles";
  style.textContent=`
    .method-results{display:grid;grid-template-columns:repeat(2,minmax(0,1fr));gap:14px;margin-top:18px}
    .method-result{min-width:0;padding:18px;border:1px solid var(--blue-200);border-radius:14px;background:var(--blue-50)}
    .method-result h3{margin:0 0 12px;color:var(--blue-950);font-size:17px}
    .method-result .result-grid{grid-template-columns:1fr;gap:9px;margin-top:0}
    .method-result .result-card{background:#fff;padding:13px}
    .method-result .result-vector{font-size:19px;margin:7px 0 4px}
    .method-explanations{display:grid;grid-template-columns:1fr 1fr;gap:14px;margin-top:14px}
    .method-explanation{min-width:0}
    .method-explanation h3{margin:0 0 9px;color:var(--blue-950);font-size:17px}
    .method-explanation .math-line{overflow-wrap:anywhere}
    @media(max-width:760px){.method-results,.method-explanations{grid-template-columns:1fr}}
  `;
  document.head.appendChild(style);
}

function makeMethodResult(title,method,priceLabel){
  const xLabels=method.x.length===2?"A₁, A₂":"A₁, A₂ и A₃";
  const yLabels=method.y.length===2?"B₁, B₂":"B₁, B₂ и B₃";
  return `<article class="method-result">
    <h3>${title}</h3>
    <div class="result-grid">
      <div class="result-card"><div class="result-caption">Стратегия первого игрока</div><div class="result-vector">x* = ${vec(method.x)}</div><div class="result-note">Вероятности ${xLabels}</div></div>
      <div class="result-card"><div class="result-caption">Стратегия второго игрока</div><div class="result-vector">y* = ${vec(method.y)}</div><div class="result-note">Вероятности ${yLabels}</div></div>
      <div class="result-card value-card"><div class="result-caption">${priceLabel}</div><div class="value-result">${fmt(method.value)}</div><div class="result-note">Цена соответствующей матричной игры</div></div>
    </div>
  </article>`;
}

function renderResult(s){
  ensureDynamicStyles();
  const grid=$("resultPanel").querySelector(".result-grid");
  grid.classList.add("method-results");
  grid.style.gridTemplateColumns="";
  grid.innerHTML=makeMethodResult("Метод 1. Исходная матрица A (2×3)",s.methodOriginal,"Цена игры v₁")+
    makeMethodResult("Метод 2. Транспонированная матрица Aᵀ (3×2)",s.methodTransposed,"Цена игры v₂");
  $("resultPanel").hidden=false;
  $("details").hidden=true;
  $("detailsBtn").setAttribute("aria-expanded","false");
  $("detailsButtonText").textContent="Развернуть решение";
}

function methodExplanation(title,method,check,kind){
  const isOriginal=kind==="original";
  const x=method.x, y=method.y, v=method.value;
  const rowPayoffs=check.rowPayoffs.map(fmt).join("; ");
  const colPayoffs=check.colPayoffs.map(fmt).join("; ");
  if(isOriginal){
    return `<article class="panel method-explanation">
      <h3>${title}</h3>
      <p>По нижней огибающей исходной матрицы A найдено x₁ = ${fmt(x[0])}, x₂ = ${fmt(x[1])}. Стратегия первого игрока: <strong>x*₁ = ${vec(x)}</strong>.</p>
      <p>Затем отдельно найдена стратегия второго игрока из условий A·y ≤ v₁ и y₁+y₂+y₃=1:</p>
      <div class="math-line"><strong>y*₁ = ${vec(y)}</strong></div>
      <p>Проверка: A·y = (${rowPayoffs}), xᵀ·A = (${colPayoffs}). Условия оптимальности выполнены: <strong>${check.success?"да":"нет"}</strong>.</p>
      <p><strong>Ответ метода 1:</strong> x*₁ = ${vec(x)}, y*₁ = ${vec(y)}, v₁ = ${fmt(v)}.</p>
    </article>`;
  }
  return `<article class="panel method-explanation">
    <h3>${title}</h3>
    <p>Рассматривается отдельная игра с транспонированной матрицей Aᵀ размера 3×2. По минимуму верхней огибающей найдено y₁ = ${fmt(y[0])}, y₂ = ${fmt(y[1])}. Стратегия второго игрока этой игры: <strong>y*₂ = ${vec(y)}</strong>.</p>
    <p>Затем независимо найдена стратегия первого игрока из условий (Aᵀ)ᵀ·x ≥ v₂ и x₁+x₂+x₃=1:</p>
    <div class="math-line"><strong>x*₂ = ${vec(x)}</strong></div>
    <p>Проверка в игре Aᵀ: Aᵀ·y = (${rowPayoffs}), xᵀ·Aᵀ = (${colPayoffs}). Условия оптимальности выполнены: <strong>${check.success?"да":"нет"}</strong>.</p>
    <p><strong>Ответ метода 2:</strong> x*₂ = ${vec(x)}, y*₂ = ${vec(y)}, v₂ = ${fmt(v)}.</p>
  </article>`;
}

function renderDetails(s){
  $("formulaOriginal").innerHTML=s.original.lines.map((l,j)=>
    `<div class="formula-item"><strong>Стратегия B${j+1}</strong>V<sub>${j+1}</sub>(x₁) = ${fmt(s.A[0][j])}x₁ + ${fmt(s.A[1][j])}(1 − x₁)</div>`).join("");
  $("formulaTransposed").innerHTML=s.transposed.lines.map((l,j)=>
    `<div class="formula-item"><strong>Строка Aᵀ${j+1}</strong>U<sub>${j+1}</sub>(y₁) = ${fmt(s.transposed.T[j][0])}y₁ + ${fmt(s.transposed.T[j][1])}(1 − y₁)</div>`).join("");

  const charts=$("details").querySelector(".charts-grid");
  let explanations=$("methodExplanations");
  if(!explanations){
    explanations=document.createElement("div"); explanations.id="methodExplanations"; explanations.className="method-explanations";
    charts.insertAdjacentElement("afterend",explanations);
  }
  explanations.innerHTML=methodExplanation("Результат и проверка метода 1",s.methodOriginal,s.methodOriginal.check,"original")+
    methodExplanation("Результат и проверка метода 2",s.methodTransposed,s.methodTransposed.check,"transposed");
  // Старые одиночные блоки из исходной разметки скрываем: вместо них показаны два независимых решения выше.
  ["candidateExplanation","yCalculation","verification"].forEach(id=>{
    const node=$(id);
    if(node){ const panel=node.closest(".panel"); if(panel) panel.hidden=true; }
  });
}

function renderSolution(s){
  renderDetails(s);
  requestAnimationFrame(()=>{
    drawChart("chartOriginal",s.original.lines,"lower",s.methodOriginal.x[0],s.original.value,"v₁","x");
    // Во втором графике по горизонтали y1 — вероятность стратегии второго игрока в игре Aᵀ.
    drawChart("chartTransposed",s.transposed.lines,"upper",s.methodTransposed.y[0],s.transposed.value,"v₂","y");
  });
}

$("solveBtn").addEventListener("click",()=>{
  $("error").textContent="";
  try{
    currentSolution=solveGame(readMatrix());
    renderResult(currentSolution);
    $("resultPanel").scrollIntoView({behavior:"smooth",block:"start"});
  }catch(e){
    $("resultPanel").hidden=true;
    $("details").hidden=true;
    $("error").textContent=e.message||"Не удалось решить игру.";
  }
});
$("exampleBtn").addEventListener("click",()=>{
  [4,2,6,1,5,3].forEach((v,i)=>$( ["a11","a12","a13","a21","a22","a23"][i] ).value=v);
  $("error").textContent="";
});
$("detailsBtn").addEventListener("click",()=>{
  const opening=$("details").hidden;
  $("details").hidden=!opening;
  $("detailsBtn").setAttribute("aria-expanded",String(opening));
  $("detailsButtonText").textContent=opening?"Свернуть решение":"Развернуть решение";
  if(opening&&currentSolution){
    renderSolution(currentSolution);
    $("details").scrollIntoView({behavior:"smooth",block:"start"});
  }
});
window.addEventListener("resize",()=>{
  if(currentSolution&&!$("details").hidden) renderSolution(currentSolution);
});
$("solveBtn").click();
