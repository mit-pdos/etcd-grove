/-
Lean-first (no Rocq counterpart).

# etcdapi: the wire format's bytes (2026-12-05, W2 of `notes/bbolt-etcdapi-proof.md`)

`examples/bbolt/etcdapi/wire.go`'s encoders as pure functions over the model's values (`ModelDefs.lean`):
what `enc`'s methods append (`encU64` ... `encResult`, `encOps`: `dec.ops`, `server.go`), and the whole
bodies of the protocol's messages, `encReq` (what the checker writes, one request per frame) and `encAns`
(what the server answers). A frame is `remote`'s (`Net/.../examples/lib/remote/Wire.lean`: the body's
length, 8 bytes little-endian, then the body; `frame_prefix_eq`), with the same bound (`maxFrame = 2^26`,
`remote.maxLen`).

Each encoder mirrors its Go method byte for byte: `enc.u64` the 8 little-endian bytes (`u64Le`),
`enc.str` the length then the bytes, `enc.op` the kind then `Bucket`, `Key`, `Val`, `End`, `Limit`,
`enc.pairs` the count then each key and value, `enc.result` the code, `Found`, `Val`, the pairs, then
the dump's count and each bucket's name and pairs. A message is a request kind's body (`Req`) or an
answer's (`Ans`); `wire.go`'s header comment lists them.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelDefs
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.remote.Wire

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open bbolt (Data BktData BoltEnt bktEnts)

/-! ## The encoders of `enc`'s methods -/

/-- `enc.u64(x)`: 8 bytes, little-endian. -/
def encU64 (x : w64) : List w8 := u64Le x

/-- `enc.byte1(x)`. -/
def encByte (x : w8) : List w8 := [x]

/-- `enc.bool1(x)`: 1 or 0. -/
def encBool (x : Bool) : List w8 := [if x then W8 1 else W8 0]

/-- `enc.str(s)`: the length, then the bytes. -/
def encStr (s : GoString) : List w8 := encU64 (W64 s.length) ++ s

/-- The entries `es` as `enc.pairs` writes them after their count: each key, then its value. -/
def encEnts (es : List BoltEnt) : List w8 := (es.map fun p => encStr p.1 ++ encStr p.2).flatten

/-- `enc.pairs(ps)`: the count, then the entries. -/
def encPairs (es : List BoltEnt) : List w8 := encU64 (W64 es.length) ++ encEnts es

/-- A result's dump as `enc.result` writes it: the count, then each bucket's name and pairs. -/
def encDump (d : List (GoString × List BoltEnt)) : List w8 :=
  encU64 (W64 d.length) ++ (d.map fun b => encStr b.1 ++ encPairs b.2).flatten

/-- `enc.result(r)`. -/
def encResult (r : ResA) : List w8 :=
  encByte r.code ++ encBool r.found ++ encStr r.val ++ encPairs r.pairs ++ encDump r.dump

/-- The results `rs` as `answer` writes them: the count, then each result. -/
def encResults (rs : List ResA) : List w8 := encU64 (W64 rs.length) ++ (rs.map encResult).flatten

section ops
variable [GooseExts]

/-- `enc.op(o)`. -/
def encOp (o : EOp) : List w8 :=
  encByte o.Kind' ++ encStr o.Bucket' ++ encStr o.Key' ++ encStr o.Val' ++ encStr o.End' ++
    encU64 o.Limit'

/-- A request's operations as the checker writes them (and `dec.ops` reads them): the count, then
each operation. -/
def encOps (ops : List EOp) : List w8 := encU64 (W64 ops.length) ++ (ops.map encOp).flatten

/-! ## The messages -/

/-- The request kinds (`reqTxn`, ..., `reqDefrag`: `iota` from 0). -/
def rTxn : w8 := W8 0
def rView : w8 := W8 1
def rShared : w8 := W8 2
def rBegin : w8 := W8 3
def rOp : w8 := W8 4
def rEnd : w8 := W8 5
def rDefrag : w8 := W8 6

/-- A request: the body of one frame the checker writes. -/
inductive Req where
  /-- `reqTxn`: `Begin(w)`, the operations, then `Commit` (if `c`) or `Rollback`. -/
  | txn (w c : Bool) (ops : List EOp)
  /-- `reqView`: `db.View` of the operations. -/
  | view (ops : List EOp)
  /-- `reqShared`: `Begin(false)`, the operations on concurrent goroutines, `Rollback`. -/
  | shared (ops : List EOp)
  /-- `reqBegin`: a session's `Begin(w)`. -/
  | begin (w : Bool)
  /-- `reqOp`: one operation of the session. -/
  | op (o : EOp)
  /-- `reqEnd`: the session's end, `Commit` if `c` (and the session is writable), else `Rollback`. -/
  | fin (c : Bool)
  /-- `reqDefrag`: a defragmentation, with the limit of entries per copy transaction. -/
  | defrag (limit : w64)

/-- A request's body, as the checker writes it (`oneShot`, `session`, `defrag`). -/
def encReq : Req → List w8
  | .txn w c ops => encByte rTxn ++ encBool w ++ encBool c ++ encOps ops
  | .view ops => encByte rView ++ encOps ops
  | .shared ops => encByte rShared ++ encOps ops
  | .begin w => encByte rBegin ++ encBool w
  | .op o => encByte rOp ++ encOp o
  | .fin c => encByte rEnd ++ encBool c
  | .defrag l => encByte rDefrag ++ encU64 l

end ops

/-- An answer: the body of one frame the server writes. -/
inductive Ans where
  /-- To `reqTxn`/`reqView`/`reqShared` (`answer`): the end's code, then each operation's result. -/
  | txn (code : w8) (rs : List ResA)
  /-- To `reqBegin`, `reqEnd`, `reqDefrag`: a code. -/
  | code (c : w8)
  /-- To `reqOp`: the operation's result. -/
  | res (r : ResA)

/-- An answer's body, as the server writes it (`answer`, `serve`, `serveSession`). -/
def encAns : Ans → List w8
  | .txn c rs => encByte c ++ encResults rs
  | .code c => encByte c
  | .res r => encResult r

/-- `maxFrame`: the longest body either side reads (`remote.maxLen`). -/
abbrev maxFrame : Nat := github_com.mit_pdos.etcd_grove.examples.lib.remote.maxLen

/-- A frame (`send`): the body's length, 8 bytes little-endian, then the body (`remote.frame`). -/
abbrev frame (body : List w8) : List w8 := github_com.mit_pdos.etcd_grove.examples.lib.remote.frame body

/-- The frames of the bodies `bs`, one after the other: a direction's bytes. -/
def frames (bs : List (List w8)) : List w8 := (bs.map frame).flatten

end bbolt_etcdapi
end EtcdGrove
end Perennial
