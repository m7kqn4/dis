"use strict";
const $ = id => document.getElementById(id);
const EPS = 1e-9;
let currentSolution = null;

function fmt(n, digits=4) {
  if (Math.abs(n)<EPS) n=0;
  if (Math.abs(n-1)<EPS) n=1;
  return Number(n.toFixed(digits)).toString().replace('.', ',');
}
const vec = a => "(" + a.map(x=>fmt(x)).join("; ") + ")";

function readMatrix() {
  const ids=["a11","a12","a13","a21","a22","a23"];
  if (ids.some(id => $(id).value.trim()==="")) throw new Error("Заполните все шесть элементов матрицы.");
  const n=ids.map(id=>Number($(id).value));
  if (n.some(x=>!Number.isFinite(x))) throw new Error("В матрице должны быть корректные числа.");
  return [n.slice(0,3),n.slice(3,6)];
}

// Three affine payoff functions Vj(t)=a1j*t+a2j*(1-t).
function makeLines(A) {
  return [0,1,2].map(j=>({slope:A[0][j]-A[1][j],intercept:A[1][j],name:`V${j+1}`}));
}
function intersections(lines) {
  const xs=[0,1];
  for(let i=0;i<3;i++) for(let j=i+1;j<3;j++) {
    const d=lines[i].slope-lines[j].slope;
    if(Math.abs(d)<EPS) continue;
    const x=(lines[j].intercept-lines[i].intercept)/d;
    if(x>=-EPS && x<=1+EPS) xs.push(Math.max(0,Math.min(1,x)));
  }
  return [...new Set(xs.map(x=>Number(x.toFixed(12))))];
}
const valuesAt=(lines,x)=>lines.map(l=>l.slope*x+l.intercept);

// Original game: maximize the lower envelope.
function solveOriginal(A) {
  const lines=makeLines(A); let xStar=0,vStar=-Infinity;
  for(const x of intersections(lines)) {
    const v=Math.min(...valuesAt(lines,x));
    if(v>vStar+EPS) {xStar=x;vStar=v;}
  }
  return {lines,x1:xStar,value:vStar};
}

// Dual game: matrix -A^T (3x2). The three lines are the payoffs
// of the dual row player's pure strategies. The minimizing upper envelope
// gives the dual value -v independently of the original graphical method.
function solveTransposed(A) {
  const lines = [0,1,2].map(j => ({
    slope: (-A[0][j])-(-A[1][j]),
    intercept: -A[1][j],
    name: `U${j+1}`
  }));
  let y1=0, dualValue=Infinity;
  for(const t of intersections(lines)) {
    const w=Math.max(...valuesAt(lines,t));
    if(w<dualValue-EPS) {y1=t;dualValue=w;}
  }
  return {lines,y1,value:dualValue};
}

// Solve two linear equations a*x+b*y=c; d*x+e*y=f.
function solve2(a,b,d,e,c,f) {
  const det=a*e-b*d;
  if(Math.abs(det)<EPS) return null;
  return [(c*e-b*f)/det,(a*f-c*d)/det];
}

// Find a feasible optimal original y=(y1,y2,y3).
// Set y3=1-y1-y2 and enumerate vertices of the feasible polygon.
function recoverY(A,v) {
  // Constraints are a*y1+b*y2 <= c.
  const C=[
    {a:-1,b:0,c:0}, {a:0,b:-1,c:0}, {a:1,b:1,c:1}
  ];
  for(let i=0;i<2;i++) C.push({
    a:A[i][0]-A[i][2], b:A[i][1]-A[i][2], c:v-A[i][2]
  });
  const candidates=[];
  for(let i=0;i<C.length;i++) for(let j=i+1;j<C.length;j++) {
    const p=solve2(C[i].a,C[i].b,C[j].a,C[j].b,C[i].c,C[j].c);
    if(!p) continue;
    const [y1,y2]=p, y3=1-y1-y2, raw=[y1,y2,y3];
    if(raw.some(z=>z < -1e-7)) continue;
    const y=raw.map(z=>Math.abs(z)<1e-8?0:z);
    const payoffs=A.map(row=>row.reduce((s,a,k)=>s+a*y[k],0));
    if(payoffs.some(z=>z>v+1e-7)) continue;
    candidates.push({y,payoffs});
  }
  if(!candidates.length) throw new Error("Не удалось восстановить стратегию y. Проверьте матрицу.");
  // Select a feasible vertex with the fewest positive probabilities.
  candidates.sort((a,b)=>a.y.filter(z=>z>1e-7).length-b.y.filter(z=>z>1e-7).length);
  return candidates[0];
}

function verify(A,x,y,v) {
  const rowPayoffs=A.map(row=>row.reduce((s,a,j)=>s+a*y[j],0));
  const colPayoffs=[0,1,2].map(j=>A[0][j]*x[0]+A[1][j]*x[1]);
  const tol=2e-6;
  const xOK=Math.abs(x[0]+x[1]-1)<tol && x.every(z=>z>=-tol);
  const yOK=Math.abs(y.reduce((s,z)=>s+z,0)-1)<tol && y.every(z=>z>=-tol);
  const rowsOK=rowPayoffs.every(z=>z<=v+tol);
  const colsOK=colPayoffs.every(z=>z>=v-tol);
  const expected=x[0]*rowPayoffs[0]+x[1]*rowPayoffs[1];
  const valueOK=Math.abs(expected-v)<tol;
  return {rowPayoffs,colPayoffs,success:xOK&&yOK&&rowsOK&&colsOK&&valueOK};
}

function solveGame(A) {
  // Each graphical method is solved independently.
  const original=solveOriginal(A);
  const transposed=solveTransposed(A);
  const valueOriginal=original.value;
  const valueDual=-transposed.value; // convert the value of -A^T back to A
  if(Math.abs(valueOriginal-valueDual)>2e-6)
    throw new Error("Два графических метода дали разные цены игры. Проверьте построение графиков и матрицу.");

  const x=[original.x1,1-original.x1];
  // Recover the second player's strategy from the independently obtained
  // value of the dual graphical problem, not from the first method's x.
  const yResult=recoverY(A,valueDual);
  const check=verify(A,x,yResult.y,valueOriginal);
  if(!check.success) throw new Error("Проверка найденных стратегий не пройдена.");
  return {A,original,transposed,x,y:yResult.y,valueOriginal,valueDual,check};
}

function drawChart(canvasId,lines,mode,xOptimal,value) {
  const canvas=$(canvasId), width=Math.max(270,canvas.clientWidth||440), height=300;
  const dpr=window.devicePixelRatio||1;
  canvas.width=Math.round(width*dpr); canvas.height=Math.round(height*dpr);
  const ctx=canvas.getContext("2d"); ctx.setTransform(dpr,0,0,dpr,0,0);
  const p={l:48,r:16,t:18,b:43}, pw=width-p.l-p.r, ph=height-p.t-p.b;
  const all=[]; lines.forEach(l=>all.push(l.intercept,l.slope+l.intercept)); all.push(value);
  let min=Math.min(...all),max=Math.max(...all);
  if(max-min<1e-8){min-=1;max+=1;}
  const m=(max-min)*.14; min-=m; max+=m;
  // Целочисленный шаг: горизонтальные линии сетки совпадают с целыми подписями.
  const tickStep=Math.max(1,Math.ceil((max-min)/4));
  min=Math.floor(min/tickStep)*tickStep;
  max=Math.ceil(max/tickStep)*tickStep;
  if(max===min)max=min+tickStep;
  const yTicks=[];
  for(let z=min;z<=max;z+=tickStep)yTicks.push(z);
  const X=x=>p.l+x*pw, Y=y=>p.t+(max-y)/(max-min)*ph;
  const colors=["#438fbd","#65ad9d","#9a86c5"];
  ctx.clearRect(0,0,width,height);
  ctx.strokeStyle="#e8f0f5";ctx.lineWidth=1;
  yTicks.forEach(z=>{
    const yy=Y(z);
    ctx.beginPath();ctx.moveTo(p.l,yy);ctx.lineTo(width-p.r,yy);ctx.stroke();
  });
  for(let i=0;i<=4;i++){
    const xx=p.l+pw*i/4;
    ctx.beginPath();ctx.moveTo(xx,p.t);ctx.lineTo(xx,height-p.b);ctx.stroke();
  }
  ctx.fillStyle="#8295a3";ctx.font="11px Arial";ctx.textAlign="center";
  for(let i=0;i<=4;i++)ctx.fillText(fmt(i/4,2),X(i/4),height-22);
  ctx.textAlign="right";
  yTicks.forEach(z=>ctx.fillText(String(z),p.l-8,Y(z)+4));
  lines.forEach((l,i)=>{
    ctx.beginPath();ctx.strokeStyle=colors[i];ctx.lineWidth=2;
    ctx.moveTo(X(0),Y(l.intercept));ctx.lineTo(X(1),Y(l.slope+l.intercept));ctx.stroke();
    const t=.78;ctx.fillStyle=colors[i];ctx.font="12px Arial";ctx.textAlign="left";
    ctx.fillText(`${mode==="lower"?"V":"U"}${i+1}`,X(t)+5,Y(l.slope*t+l.intercept)-6);
  });
  // Both graphs use lower envelopes: A for x*, -A^T for y*.
  ctx.beginPath();ctx.strokeStyle="#244e6a";ctx.lineWidth=3.5;
  for(let i=0;i<=300;i++){
    const t=i/300, vv=valuesAt(lines,t);
    const env=mode==="upper"?Math.max(...vv):Math.min(...vv);
    if(i===0)ctx.moveTo(X(t),Y(env));else ctx.lineTo(X(t),Y(env));
  }
  ctx.stroke();
  ctx.fillStyle="#244e6a";ctx.beginPath();ctx.arc(X(xOptimal),Y(value),5,0,Math.PI*2);ctx.fill();
  ctx.save();ctx.setLineDash([5,4]);ctx.strokeStyle="#7ca9c4";ctx.lineWidth=1.2;
  ctx.beginPath();ctx.moveTo(X(xOptimal),Y(value));ctx.lineTo(X(xOptimal),height-p.b);ctx.stroke();
  ctx.beginPath();ctx.strokeStyle="#9ab8ca";ctx.moveTo(p.l,Y(value));ctx.lineTo(width-p.r,Y(value));ctx.stroke();ctx.restore();
  ctx.fillStyle="#244e6a";ctx.font="bold 11px Arial";ctx.textAlign="center";
  ctx.fillText(`${mode==="lower"?"x₁":"y₁"} = ${fmt(xOptimal)}`,X(xOptimal),height-p.b+16);
  ctx.textAlign="left";ctx.fillText(`ур. = ${fmt(value)}`,Math.min(X(xOptimal)+9,width-68),Math.max(13,Y(value)-10));
  ctx.fillStyle="#8295a3";ctx.font="11px Arial";ctx.textAlign="center";
  ctx.fillText(mode==="lower"?"Вероятность x₁":"Вероятность y₁",p.l+pw/2,height-3);
}

function renderDetails(s) {
  $("formulaOriginal").innerHTML=s.A[0].map((a,j)=>
    `<div class="formula-item"><strong>Стратегия B${j+1}</strong>V<sub>${j+1}</sub>(x₁) = ${fmt(a)}x₁ + ${fmt(s.A[1][j])}(1 − x₁)</div>`).join("");
  $("formulaTransposed").innerHTML=s.A[0].map((a,j)=>
    `<div class="formula-item"><strong>Стратегия A${j+1}</strong>U<sub>${j+1}</sub>(y₁) = −${fmt(a)}y₁ − ${fmt(s.A[1][j])}(1 − y₁)</div>`).join("");

  const candidates=s.original.lines;
  const pts=intersections(candidates);
  const candidateRows=pts.map(t=>{
    const vals=valuesAt(candidates,t), lower=Math.min(...vals);
    return {t,lower};
  }).sort((a,b)=>a.t-b.t);
  $("candidateExplanation").innerHTML=`
    <p>Пусть x₁ = p, тогда x₂ = 1 − p, где 0 ≤ p ≤ 1. Для каждой чистой стратегии второго игрока получаем линейную функцию Vⱼ(x₁).</p>
    <p>Кандидатами на максимум нижней огибающей являются концы отрезка [0; 1] и точки пересечения прямых, лежащие на этом отрезке.</p>
    <div class="math-line">${candidateRows.map(o=>`x₁ = ${fmt(o.t)}: min(V₁,V₂,V₃) = ${fmt(o.lower)}`).join("<br>")}</div>
    <p>Наибольшее значение нижней огибающей равно <strong>${fmt(s.valueOriginal)}</strong>. Оно достигается при x₁ = <strong>${fmt(s.x[0])}</strong>, поэтому x₂ = <strong>${fmt(s.x[1])}</strong>.</p>
    <p>Оптимальная стратегия первого игрока: <strong>x* = ${vec(s.x)}</strong>. Цена игры: <strong>v = ${fmt(s.valueOriginal)}</strong>.</p>
    <p>На втором графике рассматривается −Aᵀ: минимум верхней огибающей равен <strong>${fmt(s.transposed.value)}</strong>, то есть <strong>−v₂</strong>.</p>`;

  const active=s.x.map((p,i)=>p>1e-7?i:-1).filter(i=>i>=0);
  const equalities=active.map(i=>
    `A<sub>${i+1}</sub>·y = ${s.A[i].map((a,j)=>`${fmt(a)}y<sub>${j+1}</sub>`).join(" + ")}`
  ).join("<br>");
  $("yCalculation").innerHTML=`
    <p>Стратегия второго игрока находится в исходной игре. Ищем вероятности y₁, y₂, y₃, для которых y₁ + y₂ + y₃ = 1, yⱼ ≥ 0, а ожидаемый выигрыш первого игрока при каждой его чистой стратегии не превосходит v₂.</p>
    <div class="math-line">${equalities}</div>
    <div class="math-line">A·y ≤ v₂·(1; 1), &nbsp; y₁ + y₂ + y₃ = 1, &nbsp; yⱼ ≥ 0.</div>
    <p>Перебираем вершины области допустимых решений и выбираем допустимую стратегию, обеспечивающую минимальный максимум выигрышей по строкам; ограничение берётся с учётом значения, найденного на графике −Aᵀ.</p>
    <div class="math-line"><strong>y* = ${vec(s.y)}</strong></div>
    <p>При этой стратегии выигрыши первого игрока для чистых стратегий A₁ и A₂ равны (${s.check.rowPayoffs.map(fmt).join("; ")}). Их максимум равен <strong>${fmt(Math.max(...s.check.rowPayoffs))}</strong>.</p>`;
  $("verification").innerHTML=`
    <p>Сумма вероятностей первого игрока: x₁ + x₂ = <strong>${fmt(s.x[0]+s.x[1])}</strong>.</p>
    <p>Сумма вероятностей второго игрока: y₁ + y₂ + y₃ = <strong>${fmt(s.y.reduce((a,b)=>a+b,0))}</strong>.</p>
    <div class="math-line">A·y = (${s.check.rowPayoffs.map(fmt).join("; ")}), все значения не превосходят v = ${fmt(s.valueOriginal)}.</div>
    <div class="math-line">xᵀ·A = (${s.check.colPayoffs.map(fmt).join("; ")}), все значения не меньше v = ${fmt(s.valueOriginal)}.</div>
    <div class="math-line"><strong>Проверка пройдена:</strong> стратегии удовлетворяют условиям оптимальности, v₁ = ${fmt(s.valueOriginal)} и v₂ = ${fmt(s.valueDual)} совпадают.</div>`;
}
function renderSolution(s){
  renderDetails(s);
  requestAnimationFrame(()=>{
    drawChart("chartOriginal",s.original.lines,"lower",s.x[0],s.valueOriginal);
    drawChart("chartTransposed",s.transposed.lines,"upper",s.transposed.y1,s.transposed.value);
  });
}
function renderResult(s){
  $("resultPanel").hidden=false;
  $("details").hidden=true;
  $("xResult").textContent=`x* = ${vec(s.x)}`;
  $("yResult").textContent=`y* = ${vec(s.y)}`;
  $("valueOriginalResult").textContent=`v₁ = ${fmt(s.valueOriginal)}`;
  $("valueDualResult").textContent=`v₂ = ${fmt(s.valueDual)}`;
  $("detailsBtn").setAttribute("aria-expanded","false");
  $("detailsButtonText").textContent="Развернуть решение";
}

$("solveBtn").addEventListener("click",()=>{
  $("error").textContent="";
  try{
    currentSolution=solveGame(readMatrix());
    renderResult(currentSolution);
    $("resultPanel").scrollIntoView({behavior:"smooth",block:"start"});
  } catch(e){
    $("resultPanel").hidden=true;
    $("details").hidden=true;
    $("error").textContent=e.message||"Не удалось решить игру.";
  }
});
$("exampleBtn").addEventListener("click",()=>{
  [4,2,6,1,5,3].forEach((v,i)=>$(["a11","a12","a13","a21","a22","a23"][i]).value=v);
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
