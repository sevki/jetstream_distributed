import {test} from "node:test";
import assert from "node:assert/strict";
import {readFile} from "node:fs/promises";
import {parseFrame,timeline} from "../src/algorithm-lab/timeline.mjs";
import {renderMap} from "../src/algorithm-lab/lab.mjs";
const input=(seq,extra={})=>({v:1,seq,at:seq*10,algo:"raft",caption:"Run",meter:"Metric",heading:"Frame "+seq,detail:"Event",state:["LEADER","F","F","F","F"],messages:[],...extra});
const parse=f=>parseFrame(JSON.stringify(f));
test("frames are complete, bounded and safe to draw",()=>{
 for(const obj of [null,input(0,{state:[]}),input(0,{messages:[[0,5,"bad"]]}),input(0,{algo:"unknown"}),input(0,{seq:1.1})])assert.equal(parse(obj),null);
 const f=parse(input(0,{caption:"<script>x</script>",state:["<text>","F","F","F","F"],messages:[[0,1,"<use href=x>"]]}));
 const svg=renderMap(f,f.algo);
 assert.match(svg,/&lt;script&gt;/);
 assert.match(svg,/&lt;text&gt;/);
 assert.match(svg,/&lt;use href=x&gt;/);
 assert.doesNotMatch(svg,/<script>|<use href=x>/);
});
test("replay head is independent of ingestion and capped retention",()=>{
 const t=timeline(4);
 assert(t.append(input(0),true));
 assert(t.append(input(1),true));
 assert.equal(t.current().seq,1);
 t.seek(0);
 assert(t.append(input(2),false));
 assert.equal(t.current().seq,0);
 assert.equal(t.peek().seq,1);
 assert(!t.append(input(2),true));
 assert(!t.append(input(3,{at:0}),true));
 assert(t.append(input(3)));
 assert(t.append(input(4)));
 assert.equal(t.count,4);
 assert.equal(t.current().seq,1);
 t.seek(t.count-1);
 assert.equal(t.current().seq,4);
});
test("sample and live UI: buffer off-live, seek, replay and jump to live",async()=>{
 const el=()=>({attrs:{},disabled:false,textContent:"",innerHTML:"",setAttribute(k,v){this.attrs[k]=v}});
 const entries=new Map();
 const getElementById=id=>{if(!entries.has(id))entries.set(id,el());return entries.get(id)};
 const tabs=["raft","swim","raymond"].map(algo=>({...el(),dataset:{algo}}));
 globalThis.document={getElementById,querySelectorAll:()=>tabs};
 globalThis.location={href:"https://lab.example/",origin:"https://lab.example",hash:""};
 globalThis.history={replaceState(){}};globalThis.addEventListener=()=>{};
 globalThis.requestAnimationFrame=fn=>queueMicrotask(fn);
 globalThis.fetch=async path=>({ok:true,json:()=>readFile(new URL("../src/algorithm-lab/"+path,import.meta.url),"utf8").then(JSON.parse)});
 let s;
 globalThis.EventSource=class {
  static CLOSED=2;
  constructor(url){s=this;this.url=url;this.listeners={};}
  close(){this.closed=true;}
  addEventListener(name,fn){this.listeners[name]=fn;}
  frame(f){this.listeners.frame({data:JSON.stringify(f)});}
 };
 const wait=()=>new Promise(r=>setTimeout(r,30));
 await import("../src/algorithm-lab/player.mjs");
 await wait();
 assert.match(getElementById("caption").textContent,/Raft/);
 getElementById("speed").value="1";
 getElementById("endpoint").value="https://feed.example/frames";
 getElementById("feed").onsubmit({preventDefault(){}});
 s.onopen();s.frame(input(9));s.onmessage({data:JSON.stringify(input(10))});await wait();
 assert.equal(getElementById("heading").textContent,"Frame 10");
 getElementById("rewind").onclick();
 s.frame(input(11));s.frame(input(11));await wait();
 assert.equal(getElementById("heading").textContent,"Frame 9");
 assert.match(getElementById("counter").textContent,/1 \/ 3 BUFFERED/);
 getElementById("live").onclick();
 assert.equal(getElementById("heading").textContent,"Frame 11");
 getElementById("replay").onclick();
 assert.equal(getElementById("heading").textContent,"Frame 9");
 getElementById("play").onclick();
 await wait();assert.equal(getElementById("heading").textContent,"Frame 9");
 getElementById("play").onclick();await new Promise(r=>setTimeout(r,55));
 assert.equal(getElementById("heading").textContent,"Frame 11");
 getElementById("disconnect").onclick();
 assert.equal(s.closed,true);
 assert.equal(getElementById("heading").textContent,"Frame 11");
});
