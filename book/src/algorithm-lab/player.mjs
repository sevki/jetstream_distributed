import {algorithms,parseFrame,timeline} from "./timeline.mjs";
import {renderMap} from "./lab.mjs";
const q=id=>document.getElementById(id);
const tabs=[...document.querySelectorAll("[data-algo]")];
const historyBuffer=timeline();
let source=null,mode="paused",timer=null,request=null,paintPending=false,rejected=0,sourceLabel="Sample";
const status=q("connection");
function stop(next="paused"){clearTimeout(timer);timer=null;mode=next;}
function closeStream(){source?.close();source=null;}
function paint(){
 const f=historyBuffer.current(),n=historyBuffer.count,i=historyBuffer.index;
 q("caption").textContent=f?.caption??"Waiting for events";
 q("meter").textContent=f?.meter??"";
 q("map").innerHTML=f?renderMap(f,f.algo):'<title id="map-title">Waiting for the first valid frame</title>';
 q("counter").textContent=f?"EVENT "+f.seq+" · "+(i+1)+" / "+n+" BUFFERED":"NO EVENTS";
 q("heading").textContent=f?.heading??"No frames to display yet";
 q("detail").textContent=f?.detail??"Load a sample or connect an event stream.";
 q("position").textContent=f?Math.max(0,(f.at-firstTime())).toLocaleString("en-GB")+" ms": "0 ms";
 const scrub=q("scrub");scrub.max=String(Math.max(0,n-1));scrub.value=String(Math.max(0,i));scrub.disabled=n<2;
 q("rewind").disabled=i<=0;q("back").disabled=i<=0;q("forward").disabled=i>=n-1;
 q("play").disabled=n<2;q("play").textContent=mode==="playing"?"Pause":"Play";
 q("replay").disabled=n<2;q("live").disabled=!source||(!n&&mode==="live");
 q("live").setAttribute("aria-pressed",String(mode==="live"));
 q("disconnect").disabled=!source;
 q("mode").textContent=sourceLabel+" · "+(mode==="live"?"following live":mode==="playing"?"replaying":"paused");
 q("invalid").textContent=rejected?rejected+" invalid "+(rejected===1?"event skipped":"events skipped"):"";
 for(const tab of tabs)tab.setAttribute("aria-pressed",String(sourceLabel==="Sample"&&tab.dataset.algo===f?.algo));
}
let startAt=0;
function firstTime(){return startAt;}
function schedulePaint(){if(!paintPending){paintPending=true;requestAnimationFrame(()=>{paintPending=false;paint()});}}
function queueStep(){
 clearTimeout(timer);
 if(mode!=="playing")return;
 const f=historyBuffer.current(),next=historyBuffer.peek();
 if(!next){stop();paint();return;}
 const speed=Number(q("speed").value);
 const delay=Math.min(2147483647,Math.max(0,(next.at-f.at)/speed));
 timer=setTimeout(()=>{if(mode!=="playing")return;historyBuffer.seek(historyBuffer.index+1);paint();queueStep();},delay);
}
function jump(i){stop();historyBuffer.seek(i);paint();}
function play(restart=false){
 if(historyBuffer.count<2)return;
 if(restart||!historyBuffer.peek())historyBuffer.seek(0);
 stop("playing");paint();queueStep();
}
async function sample(algo){
 request?.abort();const req=new AbortController();request=req;
 closeStream();stop();sourceLabel="Sample";historyBuffer.reset();rejected=0;
 status.textContent="Loading sample recording";paint();
 try{
  const reply=await fetch("./samples/"+algo+".json",{signal:req.signal});
  if(!reply.ok)throw Error("sample unavailable");
  const frames=await reply.json();if(request!==req)return;
  for(const raw of frames){const f=parseFrame(JSON.stringify(raw));if(f)historyBuffer.append(f);}
  if(!historyBuffer.count)throw Error("no valid sample frames");
  historyBuffer.seek(0);startAt=historyBuffer.current().at;
  status.textContent="Sample recording loaded";paint();
 }catch(e){if(!req.signal.aborted)status.textContent="Could not load that recording. Try another sample.";}
}
function connect(e){
 e.preventDefault();
 let url;try{url=new URL(q("endpoint").value,location.href);}
 catch{status.textContent="Enter a valid event stream URL.";return;}
 if((url.protocol!=="https:"&&!(url.protocol==="http:"&&url.origin===location.origin))||url.username||url.password||url.hash){
  status.textContent="Use an HTTPS event stream URL without credentials.";return;
 }
 request?.abort();request=null;
 closeStream();stop("live");historyBuffer.reset();sourceLabel="Stream";rejected=0;paint();
 status.textContent="Connecting…";
 const stream=new EventSource(url.href);source=stream;
 stream.onopen=()=>{if(source===stream)status.textContent="Connected · buffering incoming frames";};
 stream.onerror=()=>{if(source===stream)status.textContent=stream.readyState===EventSource.CLOSED?"Stream closed · buffer kept":"Connection interrupted · reconnecting";};
 function receive(e){
  if(source!==stream)return;
  const f=parseFrame(e.data);
  if(!f){rejected++;schedulePaint();return;}
  if(!historyBuffer.count)startAt=f.at;
  const moved=historyBuffer.append(f,mode==="live");
  if(moved)schedulePaint();
 }
 stream.onmessage=receive;
 stream.addEventListener("frame",receive);
}
q("feed").onsubmit=connect;
q("disconnect").onclick=()=>{closeStream();stop();status.textContent="Disconnected · buffer kept";paint();};
q("live").onclick=()=>{if(source){stop("live");historyBuffer.seek(historyBuffer.count-1);paint();}};
q("rewind").onclick=()=>jump(0);
q("back").onclick=()=>jump(historyBuffer.index-1);
q("forward").onclick=()=>jump(historyBuffer.index+1);
q("scrub").oninput=e=>jump(Number(e.target.value));
q("play").onclick=()=>{if(mode==="playing"){stop();paint();}else play();};
q("replay").onclick=()=>play(true);
q("speed").onchange=()=>{if(mode==="playing")queueStep();};
for(const tab of tabs)tab.onclick=()=>{history.replaceState(null,"","#"+tab.dataset.algo);sample(tab.dataset.algo);};
addEventListener("hashchange",()=>{const a=location.hash.slice(1);if(algorithms.includes(a))sample(a);});
const initial=location.hash.slice(1);sample(algorithms.includes(initial)?initial:"raft");
