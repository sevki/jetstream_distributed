# Algorithm Lab

[Open the event viewer](algorithm-lab/index.html).

The rack map only renders reported events. It does not execute [Raft](raft.md),
[SWIM](swim.md), [Raymond](raymond.md), or any verified model. Load a sample
recording or connect an SSE producer. Play follows the recorded timing; pause,
rewind, and scrubbing leave the live connection buffering in the background.
**Go live** jumps back to the newest event. **Replay** starts at the oldest
retained event. Disconnecting keeps the in-memory buffer.

## Event format

Use a GET endpoint that returns `Content-Type: text/event-stream`. If it is
on a different origin, configure CORS for the viewer's origin. The browser
does not send custom authentication headers. Use an HTTPS URL when the viewer
is on HTTPS.

Send a complete frame as JSON per `frame` event (unnamed SSE messages also
work). For example:

```text
id: 7
event: frame
data: {"v":1,"seq":7,"at":1400,"algo":"raft","caption":"Raft","meter":"Term 2","heading":"Append sent","detail":"N1 sent an entry to N2.","state":["LEADER","FOLLOW","FOLLOW","FOLLOW","FOLLOW"],"messages":[[0,1,"append"]]}

```

- `seq` strictly increases; send a non-decreasing millisecond timestamp in
  `at`. It may be relative to the start of the stream. Replay uses differences
  between timestamps. Resume with the SSE ID where possible; duplicates and
  out-of-order frames are ignored.
- `algo` is `raft`, `swim` or `raymond`; it selects the drawing, not a model.
- `state` contains five display labels, one per blade. `messages` is an
  array of `[source, destination, label]` items using zero-based blade
  indexes. Treat each frame as complete; the viewer does not infer earlier
  state from protocol events.
- The buffer retains up to 5,000 frames in one browser tab. These UI samples
  are not measured latencies, production traces, or proof evidence.
