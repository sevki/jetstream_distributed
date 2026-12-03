export const algorithms = ["raft", "swim", "raymond"];
const str = (s, n) => typeof s === "string" && s.length <= n;
export function parseFrame(raw) {
 if (typeof raw !== "string" || raw.length > 8192) return null;
 let f; try { f=JSON.parse(raw); } catch { return null; }
 if (!f || f.v!==1 || !Number.isSafeInteger(f.seq) || f.seq<0 ||
     !Number.isSafeInteger(f.at) || f.at<0 || !algorithms.includes(f.algo) ||
     !str(f.caption,100) || !str(f.meter,160) || !str(f.heading,120) || !str(f.detail,600) ||
     !Array.isArray(f.state) || f.state.length!==5 || !f.state.every(s=>str(s,16)) ||
     !Array.isArray(f.messages) || f.messages.length>4 ||
     !f.messages.every(m=>Array.isArray(m)&&m.length===3&&m.slice(0,2).every(i=>Number.isInteger(i)&&i>=0&&i<5)&&str(m[2],30))) return null;
 return f;
}
export function timeline(limit=5000) {
 let frames=[],index=-1;
 return {
  get count(){return frames.length},
  get index(){return index},
  current(){return frames[index]},
  peek(){return frames[index+1]},
  reset(){frames=[];index=-1;},
  seek(i){index=frames.length?Math.min(frames.length-1,Math.max(i,0)):-1;},
  append(frame,follow=false){
   const last=frames.at(-1);
   if(last&&(frame.seq<=last.seq||frame.at<last.at))return false;
   // Batch eviction so continuous streams do not copy a full buffer for each event.
   if(frames.length>=limit){
    const drop=Math.max(1,Math.floor(limit/10));
    frames=frames.slice(drop);
    index=Math.max(0,index-drop);
   }
   frames.push(frame);
   if(follow||index<0)index=frames.length-1;
   return true;
  }
 };
}
