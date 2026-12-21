/-
**The streamed range's chunks, in the heap and against the store** (#101 item 7, stage 1, 2026-12-21;
invariant I-R): what `EtcdServer.rangeStream`'s spec says of each chunk it sends.

- `rangeChunkM resp c`: the `*pb.RangeStreamResponse` `resp` holds the chunk `c` (`RangeChunkM`,
  `RangeStreamModel.lean`): its key-values, and on the last chunk a fresh header (revision `h`, the id
  fields owned for the gRPC layer), `Count` and `More`; before the last, no header and both zero;
- `rangeStreamReadOk E F o sv`: the read `sv` (`RangeRead`) is the store's: a certified log extending the floor
  `F` (the read's facts as unary `Range`'s `rangeReadOkM` gives them), at which `o`'s revision is not in
  the future, and `sv.rv` the revision read;
- `rangeChunkOk E F o osv k sv c resp`: the chunk sent after `k` key-values, the cursor's last read
  `osv`: `resp` holds `c`, its read is `sv`, its keys are in `o`'s range, and when `o` is served exactly
  (`rangeExact`) every chunk is of the same read (the first chunk's, `osv = none ∧ k = 0`, or the
  cursor's, `osv = some sv`) and is the slice of the result at `k` (`rangeChunkAt`).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RangeStreamDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RangeStreamModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The chunk `resp` holds `c`** (I-R): the `*pb.RangeStreamResponse` `resp`, its `RangeResponse`
not nil, with the key-values `c.kvs` (read-only); on the last chunk (`c.fin = some (h, n, m)`) a fresh
header of revision `h`, its four id fields owned (what the gRPC layer's `fillWithoutRevision` writes),
`Count` `n` and `More` `m`; before it no header, `Count` and `More` zero. -/
def rangeChunkM (resp : Loc) (c : RangeChunkM) : IProp GF :=
  iprop(∃ (rr : Loc) (sl : GoSlice) (ps : List Loc),
    structFieldRef etcdserverpb.RangeStreamResponse go!"RangeResponse" resp ↦□ rr ∗ ⌜rr ≠ null⌝ ∗
    structFieldRef etcdserverpb.RangeResponse go!"Kvs" rr ↦□ sl ∗ sl ↦*□ ps ∗ txn.kvsIs ps c.kvs ∗
    match c.fin with
    | none =>
      structFieldRef etcdserverpb.RangeResponse go!"Header" rr ↦□ (null : Loc) ∗
      structFieldRef etcdserverpb.RangeResponse go!"More" rr ↦□ false ∗
      structFieldRef etcdserverpb.RangeResponse go!"Count" rr ↦□ W64 0
    | some (h, n, m) =>
      (∃ hp : Loc, structFieldRef etcdserverpb.RangeResponse go!"Header" rr ↦□ hp ∗ ⌜hp ≠ null⌝ ∗
        structFieldRef etcdserverpb.ResponseHeader go!"Revision" hp ↦□ h ∗ ∃ (c m t l : w64),
        structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" hp ↦ c ∗
        structFieldRef etcdserverpb.ResponseHeader go!"MemberId" hp ↦ m ∗
        structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" hp ↦ t ∗
        structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" hp ↦ l) ∗
      structFieldRef etcdserverpb.RangeResponse go!"More" rr ↦□ m ∗
      structFieldRef etcdserverpb.RangeResponse go!"Count" rr ↦□ n)

/-- A chunk whose keys are in `o`'s range is a `rangeChunkIs o` (what `EtcdServer.RangeStream`'s
permission check takes). -/
theorem rangeChunkIs_of_M (o : OpFull) (resp : Loc) (c : RangeChunkM)
    (hin : ∀ kv ∈ c.kvs, auth.inRange o.key o.base.rangeEnd kv.key) :
    rangeChunkM (GF := GF) resp c ⊢ rangeChunkIs o resp := by
  iunfold rangeChunkM
  iintro ⟨%rr, %sl, %ps, #Hrr, %Hrr, #Hkvs, #Hsl, #Hps, Hfin⟩
  iunfold rangeChunkIs
  iexists rr, sl, ps, c.kvs
  iframe Hrr Hkvs Hsl Hps
  isplitr
  · ipureintro; exact Hrr
  isplitl [Hfin]
  · rcases c with ⟨kvs, _ | ⟨h, n, m⟩⟩
    · icases Hfin with ⟨#Hh, -⟩; ileft; iexact Hh
    · icases Hfin with ⟨⟨%hp, #Hh, %Hhp, -, %c, %m', %t, %l, Hc, Hm, Ht, Hl⟩, -⟩
      iright; iunfold txn.respHdrOwn; iexists hp; iframe Hh
      isplitr
      · ipureintro; exact Hhp
      iexists c, m', t, l; iframe Hc Hm Ht Hl
  · ipureintro; exact hin

/-- **The read `sv` is the store's** (I-R): its log is a lower bound of the store's (`kvLogLb`), with
its raft witness `E.Nx` and receipt, well formed, extending the floor `F`; `o`'s revision is not after
its header revision, and `sv.rv` is the revision a `Range` of `o` reads there (`rangeRev`). -/
def rangeStreamReadOk (E : apply.AEnv GF) (F : mvcc.Log) (o : OpFull) (sv : RangeRead) : IProp GF :=
  iprop(srvApi.kvLogLb E.γs sv.log ∗ E.Nx sv.log ∗ ⧖ (mvcc.logCh sv.log) ∗
    ⌜mvcc.LogWf' sv.log ∧ 2 ≤ sv.log.length ∧ sv.log.length + 3 ≤ 2 ^ 63 ∧ F <+: sv.log ∧
      sint.Z o.base.rev ≤ sint.Z sv.hdr ∧ sv.rv = sint.nat (mvcc.rangeRev sv.hdr o.base.rev)⌝)

instance rangeStreamReadOk_persistent (E : apply.AEnv GF) [hNx : ∀ l, Persistent (E.Nx l)] (F : mvcc.Log)
    (o : OpFull) (sv : RangeRead) : Persistent (rangeStreamReadOk E F o sv) := by
  unfold rangeStreamReadOk; infer_instance

/-- **The chunk `resp`, sent after `k` key-values, the cursor's last read `osv`** (I-R; the file
header): `resp` holds `c`, served from the store's read `sv`, its keys in `o`'s range; when `o` is
served exactly at `sv`, `sv` is the stream's one read (the first chunk's, or the cursor's) and `c` is
the slice of the result at `k`. -/
def rangeChunkOk (E : apply.AEnv GF) (F : mvcc.Log) (o : OpFull) (osv : Option RangeRead) (k : Nat)
    (sv : RangeRead) (c : RangeChunkM) (resp : Loc) : IProp GF :=
  iprop(rangeChunkM resp c ∗ rangeStreamReadOk E F o sv ∗
    ⌜(∀ kv ∈ c.kvs, auth.inRange o.key o.base.rangeEnd kv.key) ∧
      (rangeExact o sv → (osv = none ∧ k = 0 ∨ osv = some sv) ∧ rangeChunkAt o sv k c)⌝)

/-- A chunk is a `rangeChunkIs`. -/
theorem rangeChunkIs_of_ok (E : apply.AEnv GF) (F : mvcc.Log) (o : OpFull) (osv : Option RangeRead)
    (k : Nat) (sv : RangeRead) (c : RangeChunkM) (resp : Loc) :
    rangeChunkOk E F o osv k sv c resp ⊢ rangeChunkIs o resp := by
  iunfold rangeChunkOk
  iintro ⟨Hc, -, %Hp⟩
  iapply rangeChunkIs_of_M o resp c Hp.1 $$ Hc

/-- A store read's error is a `rangeReadErr`. -/
theorem rangeReadErr_of_result (resp : Loc) (err : GoInterface) (log : mvcc.Log) (rev : w64)
    (crev : Int) (o : OpFull) (wt : Bool) (hne : err ≠ GoInterface.nil) :
    txn.rangeResult (GF := GF) resp err log rev crev o wt ⊢ rangeReadErr err := by
  iunfold txn.rangeResult
  iunfold rangeReadErr
  iintro (⟨-, %ef, #Hef, %He⟩ | ⟨-, #He⟩ | ⟨%H, -⟩ | ⟨-, %ec, #Hec, %He⟩)
  · ileft; iexists ef; iframe Hef; ipureintro; exact He
  · iright; iright; iexact He
  · exact absurd H.2.1 hne
  · iright; ileft; iexists ec; iframe Hec; ipureintro; exact He

end defs

end EtcdGrove
end Perennial
