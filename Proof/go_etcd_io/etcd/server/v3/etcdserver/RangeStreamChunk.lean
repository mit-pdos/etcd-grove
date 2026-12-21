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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqErr
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RangeStreamModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeStreamResponse

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3 EtcdPb

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A fresh header's four id fields, owned** (I-R): what `rangeStream` leaves for the gRPC layer's
`fillWithoutRevision` to write (the default of `rangeChunkM`'s `Hd`; after the fill, the layer's own). -/
def hdrIdsOwn (hp : Loc) : IProp GF :=
  iprop(∃ (c m t l : w64),
    structFieldRef etcdserverpb.ResponseHeader go!"ClusterId" hp ↦ c ∗
    structFieldRef etcdserverpb.ResponseHeader go!"MemberId" hp ↦ m ∗
    structFieldRef etcdserverpb.ResponseHeader go!"RaftTerm" hp ↦ t ∗
    structFieldRef etcdserverpb.ResponseHeader go!"LeaderId" hp ↦ l)

/-- **The chunk `resp` holds `c`** (I-R): the `*pb.RangeStreamResponse` `resp`, its `RangeResponse`
not nil, with the key-values `c.kvs` (read-only); on the last chunk (`c.fin = some (h, n, m)`) a fresh
header of revision `h`, its four id fields as `Hd` says (owned by default, `hdrIdsOwn`: what the gRPC
layer's `fillWithoutRevision` writes; filled, at the layer's `Send`),
`Count` `n` and `More` `m`; before it no header, `Count` and `More` zero. With `resp` not nil and the runtime cells the
registered `send` needs (handler stage, #101 item 7, 2026-12-21): every level's hidden cells in
protobuf's invariant with no unknown fields (`pbMsg`: the stream reply, its `RangeResponse`, the
header), the key-values frozen as protobuf's `KeyValue`s (`kvRoC`, `txn.Range`'s `rangeRespRt`; at some
contents `cs` with no unknown fields: `kvsIs` gives the model's, `kvsRoC_kvsIs_agree`). -/
def rangeChunkM (resp : Loc) (c : RangeChunkM) (Hd : Loc → IProp GF := hdrIdsOwn) : IProp GF :=
  iprop(∃ (rr : Loc) (sl : GoSlice) (ps : List Loc) (cs : List KvC), ⌜resp ≠ null⌝ ∗
    structFieldRef etcdserverpb.RangeStreamResponse go!"RangeResponse" resp ↦□ rr ∗ ⌜rr ≠ null⌝ ∗
    structFieldRef etcdserverpb.RangeResponse go!"Kvs" rr ↦□ sl ∗ sl ↦*□ ps ∗ txn.kvsIs ps c.kvs ∗
    pbMsg etcdserverpb.RangeStreamResponse resp [] ∗ pbMsg etcdserverpb.RangeResponse rr [] ∗
    ([∗list] p;k ∈ ps;cs, kvRoC p k) ∗ ⌜∀ k ∈ cs, k.uf = []⌝ ∗
    match c.fin with
    | none =>
      structFieldRef etcdserverpb.RangeResponse go!"Header" rr ↦□ (null : Loc) ∗
      structFieldRef etcdserverpb.RangeResponse go!"More" rr ↦□ false ∗
      structFieldRef etcdserverpb.RangeResponse go!"Count" rr ↦□ W64 0
    | some (h, n, m) =>
      (∃ hp : Loc, structFieldRef etcdserverpb.RangeResponse go!"Header" rr ↦□ hp ∗ ⌜hp ≠ null⌝ ∗
        structFieldRef etcdserverpb.ResponseHeader go!"Revision" hp ↦□ h ∗
        pbMsg etcdserverpb.ResponseHeader hp [] ∗ Hd hp) ∗
      structFieldRef etcdserverpb.RangeResponse go!"More" rr ↦□ m ∗
      structFieldRef etcdserverpb.RangeResponse go!"Count" rr ↦□ n)

/-- **A range reply's key-values, frozen** (`txn.rangeRespRt`'s, at its `Kvs` slice `sl` and elements
`ps`): what `rangeChunkM` keeps of `txn.Range`'s runtime cells. -/
theorem rangeRespRt_kvs (resp : Loc) (sl : GoSlice) (ps : List Loc) :
    txn.rangeRespRt (GF := GF) resp ⊢ structFieldRef etcdserverpb.RangeResponse go!"Kvs" resp ↦□ sl -∗
      sl ↦*□ ps -∗ ∃ cs : List KvC, ([∗list] p;k ∈ ps;cs, kvRoC p k) ∗ ⌜∀ k ∈ cs, k.uf = []⌝ := by
  iintro #Hrt #HS #HL
  iunfold txn.rangeRespRt at Hrt
  icases Hrt with ⟨-, %h3, %sl', %ps', %cs, -, -, #HS', #HL', #Hok, %Huf⟩
  ihave %e1 := typedPointsto_agree_wand _ _ _ _ _ $$ HS HS'
  subst sl'
  ihave %e2 := ownSlice_agree _ _ _ _ _ $$ HL HL'
  subst ps'
  iexists cs
  iframe Hok
  ipureintro; exact Huf

/-- A chunk whose keys are in `o`'s range is a `rangeChunkIs o` (what `EtcdServer.RangeStream`'s
permission check takes). -/
theorem rangeChunkIs_of_M (o : OpFull) (resp : Loc) (c : RangeChunkM)
    (hin : ∀ kv ∈ c.kvs, auth.inRange o.key o.base.rangeEnd kv.key) :
    rangeChunkM (GF := GF) resp c ⊢ rangeChunkIs o resp := by
  iunfold rangeChunkM
  iintro ⟨%rr, %sl, %ps, %cs, -, #Hrr, %Hrr, #Hkvs, #Hsl, #Hps, -, -, -, -, Hfin⟩
  iunfold rangeChunkIs
  iexists rr, sl, ps, c.kvs
  iframe Hrr Hkvs Hsl Hps
  isplitr
  · ipureintro; exact Hrr
  isplitl [Hfin]
  · rcases c with ⟨kvs, _ | ⟨h, n, m⟩⟩
    · icases Hfin with ⟨#Hh, -⟩; ileft; iexact Hh
    · icases Hfin with ⟨⟨%hp, #Hh, %Hhp, -, -, HI⟩, -⟩
      iunfold hdrIdsOwn at HI
      icases HI with ⟨%c, %m', %t, %l, Hc, Hm, Ht, Hl⟩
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
    (sv : RangeRead) (c : RangeChunkM) (resp : Loc) (Hd : Loc → IProp GF := hdrIdsOwn) : IProp GF :=
  iprop(rangeChunkM resp c Hd ∗ rangeStreamReadOk E F o sv ∗
    ⌜(∀ kv ∈ c.kvs, auth.inRange o.key o.base.rangeEnd kv.key) ∧
      (rangeExact o sv → (osv = none ∧ k = 0 ∨ osv = some sv) ∧ rangeChunkAt o sv k c)⌝)

/-- **`rangeStream`'s loop phase** (I-R; `EtcdServer__rangeStream.lean`'s invariant): before the first
page (`ph = none`) the request's revision `R`, key `kc` and the first limit, no header revision `hrv`,
nothing sent, the floor `F` certified; after it (`ph = some sv1`, the first page's read `sv1`, the
stream's one read when the revision is `≥ 0`) `hrv` its header revision (not `0`), `R` pinned to it
(`rstream.rpin`) and, when `o` is served exactly at `sv1`, the next page's facts (`rstream.pageAt`). -/
def rangeLoopPh (E : apply.AEnv GF) (F : mvcc.Log) (o : OpFull) (ph : Option RangeRead) (k : Nat)
    (kc : GoString) (R lp hrv : w64) (osv : Option RangeRead) : IProp GF :=
  match ph with
  | none => iprop(⌜hrv = W64 0 ∧ osv = none ∧ k = 0 ∧ kc = o.key ∧ R = o.base.rev ∧
      lp = rstream.lp0 o⌝ ∗ srvApi.kvLogLb E.γs F)
  | some sv1 => iprop(rangeStreamReadOk E F o sv1 ∗ ⌜hrv = sv1.hdr ∧ sv1.hdr ≠ W64 0 ∧
      R = rstream.rpin o sv1 ∧ (0 ≤ sint.Z o.base.rev → osv = some sv1) ∧
      (rangeExact o sv1 → rstream.pageAt o sv1.st kc R lp k)⌝)

instance rangeLoopPh_persistent (E : apply.AEnv GF) [hNx : ∀ l, Persistent (E.Nx l)] (F : mvcc.Log)
    (o : OpFull) (ph : Option RangeRead) (k : Nat) (kc : GoString) (R lp hrv : w64)
    (osv : Option RangeRead) : Persistent (rangeLoopPh E F o ph k kc R lp hrv osv) := by
  unfold rangeLoopPh; cases ph <;> infer_instance

/-- The floor a page reads above: `F` before the first page, the first page's log after it. -/
theorem rangeLoopPh_floor (E : apply.AEnv GF) (F : mvcc.Log) (o : OpFull) (ph : Option RangeRead)
    (k : Nat) (kc : GoString) (R lp hrv : w64) (osv : Option RangeRead) :
    rangeLoopPh E F o ph k kc R lp hrv osv ⊢ ∃ fl : mvcc.Log, srvApi.kvLogLb E.γs fl ∗
      ⌜F <+: fl ∧ ∀ sv1, ph = some sv1 → fl = sv1.log⌝ := by
  unfold rangeLoopPh
  cases ph with
  | none =>
    iintro ⟨-, #H⟩
    iexists F; iframe H; ipureintro; exact ⟨List.prefix_refl _, fun _ h => by cases h⟩
  | some sv1 =>
    iintro ⟨Hr, -⟩
    iunfold rangeStreamReadOk at Hr
    icases Hr with ⟨#H, -, -, %Hp⟩
    iexists sv1.log; iframe H; ipureintro
    exact ⟨Hp.2.2.2.1, fun _ h => by cases h; rfl⟩

/-- A chunk is a `rangeChunkIs`. -/
theorem rangeChunkIs_of_ok (E : apply.AEnv GF) (F : mvcc.Log) (o : OpFull) (osv : Option RangeRead)
    (k : Nat) (sv : RangeRead) (c : RangeChunkM) (resp : Loc) :
    rangeChunkOk E F o osv k sv c resp ⊢ rangeChunkIs o resp := by
  iunfold rangeChunkOk
  iintro ⟨Hc, -, %Hp⟩
  iapply rangeChunkIs_of_M o resp c Hp.1 $$ Hc

/-- The request, its three rewritten fields owned, is a `rangeRequestBack`. -/
theorem rangeRequestBack_of_at (r : Loc) (o : OpFull) :
    txn.rangeRequestAt (GF := GF) r (DFrac.own 1) o ⊢ rangeRequestBack r := by
  iunfold txn.rangeRequestAt
  iintro ⟨-, %ksl, %esl, %k, %e, %rev, %limit, %order, %target, %ser, %ko, %co, %minM, %maxM, %minC,
    %maxC, HK, -, -, -, Hlim, Hrev, -⟩
  iunfold rangeRequestBack
  iexists ksl, rev, limit
  iframe HK Hlim Hrev

/-- A store read's error is a `rangeReadErr`. -/
theorem rangeReadErr_of_result (resp : Loc) (err : GoInterface) (log : mvcc.Log) (rev : w64)
    (crev : Int) (o : OpFull) (wt : Bool) {E : GoInterface → IProp GF} (hne : err ≠ GoInterface.nil) :
    txn.rangeResult (GF := GF) resp err log rev crev o wt E ⊢ rangeReadErr err E := by
  iunfold txn.rangeResult
  iunfold rangeReadErr
  iintro (⟨-, %ef, #Hef, %He⟩ | ⟨-, #He⟩ | ⟨%H, -⟩ | ⟨-, %ec, #Hec, %He⟩)
  · ileft; iexists ef; iframe Hef; ipureintro; exact He
  · iright; iright; iexact He
  · exact absurd H.2.1 hne
  · iright; ileft; iexists ec; iframe Hec; ipureintro; exact He

end defs

section errs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (Moved from `EtcdServer__Range.lean`, 2026-12-21, for `rangeStream`'s proof.) A range's error: no response, and one the gRPC layer can take (mvcc's `ErrFutureRev`, or
the context's error wrapped by `fmt.Errorf`'s `%w` (`applyErrIs_ctxErrorf`), or (M2, S1) mvcc's
`ErrCompacted`). -/
theorem rangeResult_errIs [_root_.Perennial.errors.Assumptions] (resp : Loc) (err : GoInterface)
    (log : mvcc.Log) (rev : w64) (crev : Int) (o : OpFull) (wt : Bool) (hne : err ≠ GoInterface.nil)
    (hleaf : ∀ x : Loc, errLeaf ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #x⟩) :
    errVarLeaf (GF := GF) go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ⊢
      errVarLeaf (GF := GF) go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted -∗
      (□ ∀ c : GoInterface, context.isCtxErr c -∗ applyErrIs c) -∗
      txn.rangeResult resp err log rev crev o wt -∗ ⌜resp = null⌝ ∗ applyErrIs err := by
  iintro #Hv #Hvc #Hctx
  iunfold txn.rangeResult
  iintro (⟨%H, %ef, #Hef, %He⟩ | ⟨%H, #He⟩ | ⟨%H, -⟩ | ⟨%H, %ec, #Hec, %He⟩)
  · isplitr
    · ipureintro; exact H.2
    iapply errVar_applyErrIs _ _ $$ Hv
    iexists ef; iframe Hef; ipureintro; exact He
  · isplitr
    · ipureintro; exact H.2.2.2.1
    ihave #He' := mvcc.rangeKeysErr_ctxErrorf _ $$ He
    iapply applyErrIs_ctxErrorf _ hleaf $$ He' Hctx
  · exact absurd H.2.1 hne
  · isplitr
    · ipureintro; exact H.2.2
    iapply errVar_applyErrIs _ _ $$ Hvc
    iexists ec; iframe Hec; ipureintro; exact He

/-- **A range's error under the request context's `κ`**: no response, and an error the request leaves the
server with (`reqErrIs κ`): mvcc's `ErrFutureRev` or `ErrCompacted` (`applyErrIs`), or `rangeKeys`' `%w` of the
context's error (`mvcc.rangeKeysErr err κ.errIs`). At `ctxK`, `rangeResult_errIs` with `reqErrIs_ctxK`. -/
theorem rangeResult_reqErrIs [_root_.Perennial.errors.Assumptions] (κ : mvcc.CtxErrK GF) (resp : Loc)
    (err : GoInterface) (log : mvcc.Log) (rev : w64) (crev : Int) (o : OpFull) (wt : Bool)
    (hne : err ≠ GoInterface.nil) :
    errVarLeaf (GF := GF) go_etcd_io.etcd.server.v3.storage.mvcc.ErrFutureRev ⊢
      errVarLeaf (GF := GF) go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted -∗
      txn.rangeResult resp err log rev crev o wt κ.errIs -∗ ⌜resp = null⌝ ∗ reqErrIs κ err := by
  iintro #Hv #Hvc
  iunfold txn.rangeResult
  iintro (⟨%H, %ef, #Hef, %He⟩ | ⟨%H, #He⟩ | ⟨%H, -⟩ | ⟨%H, %ec, #Hec, %He⟩)
  · isplitr
    · ipureintro; exact H.2
    iapply reqErrIs_apply
    iapply errVar_applyErrIs _ _ $$ Hv
    iexists ef; iframe Hef; ipureintro; exact He
  · isplitr
    · ipureintro; exact H.2.2.2.1
    iapply reqErrIs_rangeKeys $$ He
  · exact absurd H.2.1 hne
  · isplitr
    · ipureintro; exact H.2.2
    iapply reqErrIs_apply
    iapply errVar_applyErrIs _ _ $$ Hvc
    iexists ec; iframe Hec; ipureintro; exact He

end errs

end EtcdGrove
end Perennial
