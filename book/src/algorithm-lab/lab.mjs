const traces={
 raft:{caption:"Raft · replicate one log entry", initial:["LEADER","FOLLOW","FOLLOW","FOLLOW","FOLLOW"], steps:[
  ["Leader elected","N1 leads term 2. The five voters agree on a committed prefix ending at index 3.",[],{},"term 2 · commit 3 · quorum 3/5"],
  ["Append locally","N1 stores entry 4 and sends AppendEntries. One local copy cannot commit it.",[[0,1,"append"],[0,3,"append"]],{0:"LOG 4"},"entry 4 · 1/5 stored · commit 3"],
  ["A majority stores entry 4","N2 and N4 acknowledge the term-2 entry. Counting N1 gives three of the five voters; N1 can advance commit to 4.",[[1,0,"ack"],[3,0,"ack"]],{0:"COMMIT 4",1:"LOG 4",3:"LOG 4"},"entry 4 · 3/5 stored · commit 4"],
  ["Followers learn the commit index","N1 sends its updated commit index to followers. Lagging N3 and N5 receive the entry as well.",[[0,2,"append + commit"],[0,4,"append + commit"]],{1:"COMMIT 4",2:"COMMIT 4",3:"COMMIT 4",4:"COMMIT 4"},"entry 4 · 5/5 stored · commit 4"]]},
 swim:{caption:"SWIM · detect and spread a failure", initial:["ALIVE","ALIVE","ALIVE","ALIVE","ALIVE"], steps:[
  ["Start with local views","All five nodes start with the same local view. They do not need a leader or a majority to update membership.",[],{},"observer N1 · N3 alive"],
  ["Direct probe times out","N1 pings N3. The direct path returns no acknowledgement, which alone is not enough to declare a failure.",[[0,2,"ping"]],{2:"NO ACK"},"observer N1 · direct timeout"],
  ["Ask another node to probe","N1 asks N4 to ping N3 on its behalf. That indirect probe also produces no acknowledgement.",[[0,3,"ping-req"],[3,2,"ping"]],{2:"NO ACK"},"observer N1 · indirect timeout"],
  ["Gossip suspicion","N1 marks N3 Suspect in its view and spreads that record. Other nodes can still have an earlier view.",[[0,1,"suspect"]],{2:"SUSPECT"},"observer N1 · N3 suspect"],
  ["Suspicion expires","No higher-incarnation Alive refutation arrived in time. N1 marks N3 Dead locally and gossips the update; other views can converge later.",[[0,3,"dead update"]],{2:"DEAD"},"observer N1 · N3 dead"]]},
 raymond:{caption:"Raymond · route one token", initial:["TOKEN","HOLDER N1","HOLDER N1","HOLDER N2","HOLDER N3"], steps:[
  ["One token, directed tree","N1 holds the token. Each other node’s holder pointer gives a direction towards it along the tree.",[],{},"token N1 · nobody in critical section"],
  ["N4 requests entry","N4 queues its own request and sends a request to N2, its holder.",[[3,1,"request"]],{3:"WAITING"},"token N1 · N4 waiting"],
  ["N2 forwards the demand","N2 queues N4 and sends one request towards its holder, N1.",[[1,0,"request"]],{1:"QUEUE N4"},"token N1 · N2 queues N4"],
  ["N1 passes the token","N1 grants the request to N2 and points towards N2. N2 has the only token; it will serve its queued neighbour.",[[0,1,"token"]],{0:"HOLDER N2",1:"TOKEN"},"token N2 · transit complete"],
  ["N4 enters the critical section","N2 passes the token to N4 and points towards N4. Only N4 holds the token and can enter.",[[1,3,"token"]],{1:"HOLDER N4",3:"IN CS"},"token N4 · N4 in critical section"]]}
};
export function frame(name,index){
 const trace=traces[name],step=Math.min(trace.steps.length-1,Math.max(0,index));
 const state=[...trace.initial];
 for(const row of trace.steps.slice(0,step+1))for(const [n,value] of Object.entries(row[3]))state[n]=value;
 const [heading,detail,messages,,meter]=trace.steps[step];
 return {caption:trace.caption,heading,detail,messages,meter,state,step,total:trace.steps.length};
}
const projection=([x,y,z=0])=>[x+.58*y,252+.45*y-z*.95];
const coords=points=>points.map(p=>projection(p).join(",")).join(" ");
const poly=(points,fill,stroke="#314a51")=>'<polygon points="'+coords(points)+'" fill="'+fill+'" stroke="'+stroke+'" stroke-width=".8"/>';
const line=(points,stroke,w,extra="")=>'<polyline points="'+coords(points)+'" fill="none" stroke="'+stroke+'" stroke-width="'+w+'" stroke-linejoin="round" '+extra+'/>';
const text=(x,y,word,cls,anchor="start")=>'<text x="'+x+'" y="'+y+'" class="'+cls+'" text-anchor="'+anchor+'">'+word+'</text>';
function box(x,y,z,w,d,h,palette){
 const a=[x,y,z+h], b=[x+w,y,z+h], c=[x+w,y+d,z+h], e=[x,y+d,z+h];
 return poly([a,b,c,e],palette[0])+poly([e,c,[x+w,y+d,z],[x,y+d,z]],palette[1])+poly([b,c,[x+w,y+d,z],[x+w,y,z]],palette[2]);
}
const racks=[{x:108,y:49,zone:"eu-west-1a",ids:[0,1]},{x:296,y:49,zone:"eu-west-1b",ids:[2,3]},{x:622,y:49,zone:"us-east-1a",ids:[4]}];
const nodes=racks.flatMap(r=>r.ids.map((id,i)=>({id,x:r.x,y:r.y,z:43+i*30})));
const colours={"LEADER":"#57e0b1","COMMIT 4":"#57e0b1","TOKEN":"#f5c453","IN CS":"#f5c453","DEAD":"#f07b78","SUSPECT":"#f3c26b","NO ACK":"#f3c26b"};
function rack(r,states){
 const {x,y}=r; const steel=["#6a8993","#324e58","#233941"];
 let s=box(x,y,14,79,51,5,steel)+box(x,y,18,4,50,106,steel)+box(x+75,y,18,4,50,106,steel);
 for(let i=0;i<4;i++){
  const z=24+i*25,id=r.ids[i];const idle=id===undefined;
  s+=box(x+5,y,z,69,50,idle?2:20,idle?steel:["#4f6971","#223c45","#162c36"]);
  if(!idle){
   const v=states[id],t=projection([x+11,y+51,z+8]);const glow=colours[v]??"#80b7ad";
   s+='<circle cx="'+t[0]+'" cy="'+(t[1]-3)+'" r="2.9" fill="'+glow+'"/>'+text(t[0]+6,t[1]+2,"N"+(id+1),"blade-label");
   const [lx,ly]=projection([x+1,y+54,z+6]);s+=text(lx+81,ly,v,"rack-name");
   for(let j=0;j<4;j++){let [u,p]=projection([x+43+j*5,y+51,z+8]);s+='<path d="M'+u+' '+(p-5)+'v7" stroke="#58747e" stroke-width="1.4"/>';}
  }
 }
 s+=box(x,y,123,79,51,7,steel);
 let [tx,ty]=projection([x+6,y+51,127]);s+=text(tx,ty+3,"12U","blade-label");
 for(let j=0;j<12;j++)for(const dx of [2,77]){let [u,v]=projection([x+dx,y+51,21+j*9]);s+='<circle cx="'+u+'" cy="'+v+'" r=".8" fill="#aebfc2"/>';}
 return s;
}
function renderMap(model,mode){
 let s='<title id="map-title">'+model.caption+'. '+model.state.map((v,i)=>"N"+(i+1)+": "+v).join(", ")+'.</title>';
 s+=box(43,18,-12,423,135,14,["#a7bcb9","#728f91","#668184"]);
 s+=box(560,18,-12,224,135,14,["#a7bcb9","#728f91","#668184"]);
 s+=text(297,364,"EU-WEST · DUBLIN","region","middle")+text(719,364,"US-EAST · VIRGINIA","region","middle")+text(547,154,"ATLANTIC","ocean","middle");
 for(const r of racks){
  const {x,y}=r;
  s+=box(x-26,y-7,2,159,86,6,["#a6c8c4","#588989","#4f7778"]);
  const [tx,ty]=projection([x-24,y+78,8]);
  s+='<rect x="'+tx+'" y="'+ty+'" width="112" height="21" rx="4" fill="#24434a"/>'+text(tx+9,ty+15,r.zone,"zone-name");
 }
 if(mode==="raymond"){
  for(const [a,b] of [[0,1],[0,2],[1,3],[2,4]]){
   const u=nodes[a],v=nodes[b];
   s+=line([[u.x+39,112,11],[u.x+39,145+a*2,11],[v.x+51,145+a*2,11],[v.x+51,113,11]],"#45626c",2);
  }
 } else{
  s+=line([[146,112,11],[146,145,11],[661,145,11],[661,112,11]],"#637d83",2);
  s+=line([[336,112,11],[336,145,11]],"#637d83",2);
 }
 for(const r of racks)s+=rack(r,model.state);
 for(const [i,[a,b,word]] of model.messages.entries()){
  const u=nodes[a],v=nodes[b],ax=u.x+44,bx=v.x+44,rail=28+i*24;
  const [tx,ty]=projection([(ax+bx)/2,rail,176]);
  s+=line([[ax,u.y+24,134],[ax,rail,174],[bx,rail,174],[bx,v.y+24,134]],"#b27419",3,'stroke-dasharray="5 5" class="pulse"');
  const [ex,ey]=projection([bx,v.y+24,134]);s+='<circle cx="'+ex+'" cy="'+ey+'" r="4" fill="#ffd171" stroke="#81500b"/>';
  const w=word.length*7.1+14;
  s+='<rect x="'+(tx-w/2)+'" y="'+(ty-15)+'" width="'+w+'" height="19" rx="3" fill="#ffce70"/>'+text(tx,ty-2,word,"msg-label","middle");
 }
 return s;
}
if(typeof document!=="undefined"){
 const q=s=>document.querySelector(s), tabs=[...document.querySelectorAll("[data-algo]")];
 let mode=Object.hasOwn(traces,location.hash.slice(1))?location.hash.slice(1):"raft",step=0;
 function paint(){
  const m=frame(mode,step);
  q("#caption").textContent=m.caption;q("#meter").textContent=m.meter;q("#map").innerHTML=renderMap(m,mode);
  q("#counter").textContent="STEP "+(step+1)+" / "+m.total;q("#heading").textContent=m.heading;q("#detail").textContent=m.detail;
  q("#back").disabled=step===0;q("#next").disabled=step===m.total-1;
  for(const t of tabs)t.setAttribute("aria-pressed",String(t.dataset.algo===mode));
 }
 function setMode(next){if(!Object.hasOwn(traces,next))return;mode=next;step=0;paint()}
 for(const t of tabs)t.onclick=()=>{setMode(t.dataset.algo);history.replaceState(null,"","#"+mode)};
 addEventListener("hashchange",()=>setMode(location.hash.slice(1)));
 q("#back").onclick=()=>{if(step>0)step--;paint()};
 q("#next").onclick=()=>{if(step<traces[mode].steps.length-1)step++;paint()};
 q("#reset").onclick=()=>{step=0;paint()};
 paint();
}
