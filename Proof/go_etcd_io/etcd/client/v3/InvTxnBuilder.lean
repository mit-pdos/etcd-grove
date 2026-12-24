/-
**The client's transaction builder over gRPC** (`client/v3/txn.go`; the vertical slice's unit V2,
2026-10-14): the state of a `*txn` (`kv.Txn`'s result) as a builder of the transaction model
(`TxnBuild`, the cache's `txnBuilderSpec`'s state). Lean-first (no Rocq counterpart).

**The builder** (`txnObjAt tp addr ci cd b`, owned by the caller: the builder is used by one
goroutine): the `*kv` it was made from (over a connection to the server at `addr`), its context (with
`ctxErrClient`, for `Commit`'s `ContextError`), its mutex (`txn.mu`: an invariant with nothing in
it; every method locks it), the flags `cif`, `cthen`, `celse` (`b`'s), and the comparisons and
operations so far as the requests `Commit` sends: `cmps` the `*pb.Compare`s of `b.model.cmps`
(clones of the caller's: `Cmp.Clone`), `sus` and `fas` the `*pb.RequestOp`s of the then- and
else-operations' wire models (`opWire`; `Op.toRequestOp`'s), each slice with its spare capacity
(the methods append to them). The operations are gets, puts, deletes (`txnOpOf`'s) and, since
2026-10-30, nested transactions of them (`OpT.txnOps`, as `txnBuilderSpecO` takes them;
`notes/txn-nested.md`); `Commit` sends `txnWireOf b.model`. `Then` and `Else` ask of their arguments only which
requests they send (`OpT.Sends`, 2026-12-24: `OpT.txnOps`' operations, or gets at any revision).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvKVConn
public import Proof.go_etcd_io.etcd.client.v3.TxnFrozen
public import Perennial.Proof.sync.Base

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

/-! ## The operations a builder is given -/

section sends
variable [GooseExts]

/-- **The operations `ts` (`Then`'s or `Else`'s arguments) are sent as the transaction operations `ops`** (2026-12-24):
their leaves are gets, puts and deletes, a put ignoring the value has none (`Op.toRequestOp`'s premise), and their
requests are those of `ops`. A get may name a revision (`WithRev`): what etcd answers is `Commit`'s business. -/
def OpT.Sends (ts : List OpT) (ops : List TxnOp) : Prop :=
  (∀ o ∈ OpT.leavesL ts, (o.t = W64 1 ∨ o.t = W64 2 ∨ o.t = W64 3) ∧
    (o.t = W64 2 → o.ignoreValue = true → o.val = [])) ∧ OpT.wireL ts = ops.map opWire

/-- Trees that stand for transaction operations (`OpT.txnOps`) are sent as them. -/
theorem OpT.sends_of_txnOps {ts : List OpT} {ops : List TxnOp} (h : OpT.txnOps ts = some ops) : OpT.Sends ts ops :=
  ⟨OpT.txnOps_leaves' ts ops h, OpT.wireL_txnOps ts ops h⟩

/-- Gets, at any revisions, are sent as gets. -/
theorem OpT.sends_gets (os : List OpFull) (h : ∀ o ∈ os, o.t = W64 1) :
    OpT.Sends (os.map OpT.leaf) (os.map TxnOp.get) := by
  refine ⟨fun o ho => ?_, ?_⟩
  · rw [leavesL_leaves] at ho
    have := h o ho
    exact ⟨Or.inl this, fun h2 => absurd (this.symm.trans h2) (by decide)⟩
  · rw [OpT.wireL_map, List.map_map, List.map_map]
    refine List.map_congr_left fun o ho => ?_
    simp only [Function.comp, OpT.wire, opWire, leafWire, ite_eq_left (h o ho)]

theorem OpT.Sends.length {ts : List OpT} {ops : List TxnOp} (h : OpT.Sends ts ops) : ops.length = ts.length := by
  have := congrArg List.length h.2
  rw [OpT.wireL_map, List.length_map, List.length_map] at this
  exact this.symm

/-- `Sends`, position by position. -/
theorem OpT.Sends.getElem {ts : List OpT} {ops : List TxnOp} (h : OpT.Sends ts ops) {i : Nat} {t : OpT}
    (hi : ts[i]? = some t) : ∃ op, ops[i]? = some op ∧ OpT.wire t = opWire op ∧
      ∀ o ∈ t.leaves, (o.t = W64 1 ∨ o.t = W64 2 ∨ o.t = W64 3) ∧ (o.t = W64 2 → o.ignoreValue = true → o.val = []) := by
  have h2 := congrArg (·[i]?) h.2
  simp only [OpT.wireL_map, List.getElem?_map, hi, Option.map_some] at h2
  cases hop : ops[i]? with
  | none => rw [hop] at h2; cases h2
  | some op =>
    rw [hop] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    exact ⟨op, rfl, h2, fun o ho => h.1 o (mem_leavesL (List.mem_of_getElem? hi) ho)⟩

end sends

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **The `*txn` `tp` is a builder at the state `b`** (see the file header). -/
def txnObjAt (tp : Loc) (addr : List GoString) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (b : TxnBuild) : IProp GF :=
  iprop(⌜tp ≠ null⌝ ∗ ∃ (api : Loc) (cosl csl ssl fsl : GoSlice) (cps sps fps : List Loc)
      (iw : Bool),
    structFieldRef go_etcd_io.etcd.client.v3.txn go!"kv" tp ↦□ api ∗ kvObjAt api addr ∗
    structFieldRef go_etcd_io.etcd.client.v3.txn go!"ctx" tp ↦□ GoInterface.ok ci ∗
    ctxOk ci cd ∗ ctxErrClient ci cd ∗
    (∃ γm, sync.isMutex γm (structFieldRef go_etcd_io.etcd.client.v3.txn go!"mu" tp) iprop(True)) ∗
    structFieldRef go_etcd_io.etcd.client.v3.txn go!"cif" tp ↦ b.cif ∗
    structFieldRef go_etcd_io.etcd.client.v3.txn go!"cthen" tp ↦ b.cthen ∗
    structFieldRef go_etcd_io.etcd.client.v3.txn go!"celse" tp ↦ b.celse ∗
    structFieldRef go_etcd_io.etcd.client.v3.txn go!"isWrite" tp ↦ iw ∗
    structFieldRef go_etcd_io.etcd.client.v3.txn go!"cmps" tp ↦ csl ∗ csl ↦* cps ∗
      ownSliceCap Loc csl (DFrac.own 1) ∗ cmpsFrozenAt cps b.model.cmps ∗
    structFieldRef go_etcd_io.etcd.client.v3.txn go!"sus" tp ↦ ssl ∗ ssl ↦* sps ∗
      ownSliceCap Loc ssl (DFrac.own 1) ∗ reqOpsFrozenAt sps (b.model.thenOps.map opWire) ∗
    structFieldRef go_etcd_io.etcd.client.v3.txn go!"fas" tp ↦ fsl ∗ fsl ↦* fps ∗
      ownSliceCap Loc fsl (DFrac.own 1) ∗ reqOpsFrozenAt fps (b.model.elseOps.map opWire) ∗
    structFieldRef go_etcd_io.etcd.client.v3.txn go!"callOpts" tp ↦□ cosl ∗ callOptsAt cosl)

/-- (errdesc stage 1, 2026-11-20) A builder's context's outgoing metadata, some `om`. -/
theorem txnObjAt_outMD (tp : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (b : TxnBuild) :
    txnObjAt (GF := GF) tp addr ci cd b ⊢ txnObjAt tp addr ci cd b ∗ ∃ om, metadata.outMD ci om := by
  iintro H
  unfold txnObjAt
  icases H with ⟨%Hnn, %api, %cosl, %csl, %ssl, %fsl, %cps, %sps, %fps, %iw, #H1, #H2, #H3, #Hctx, H⟩
  ihave #HctxO := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at HctxO
  icases HctxO with ⟨%om, #Hom⟩
  isplitl
  · isplitl []
    · ipureintro; exact Hnn
    iexists api, cosl, csl, ssl, fsl, cps, sps, fps, iw
    iframe H
    iframe #
  · iexists om; iexact Hom

/-- **The `*txn` `tp` was made from the `*kv` `api`** (persistent; 2026-10-20, linkv-txn stage
A): its `kv` field, which `kv.Txn` returns, so that a caller knows the builder's connection. -/
def txnKvIs (tp api : Loc) : IProp GF :=
  iprop(structFieldRef go_etcd_io.etcd.client.v3.txn go!"kv" tp ↦□ api)

instance txnKvIs_persistent (tp api : Loc) : Persistent (txnKvIs (GF := GF) tp api) := by
  unfold txnKvIs; infer_instance

/-- **A transaction's precondition on a `*txn`** (2026-10-20, linkv-txn stage A; `kvReqPre`'s):
persistent, or (2026-10-21, D29) ordinary over a refusal-free connection. -/
def txnReqPre (tp : Loc) (addr : List GoString) (P : IProp GF) : IProp GF :=
  iprop(□ ▷ P ∨ (kvWriteNR addr ∗ ▷ P))

theorem txnReqPre_box (tp : Loc) (addr : List GoString) (P : IProp GF) :
    (□ ▷ P : IProp GF) ⊢ txnReqPre tp addr P := by
  unfold txnReqPre; iintro #H; ileft; iexact H

/-- A `*txn`'s precondition is its `*kv`'s. -/
theorem txnReqPre_kv (tp api : Loc) (addr : List GoString) (P : IProp GF) :
    txnKvIs tp api ∗ txnReqPre tp addr P ⊢ kvReqPre api addr P := by
  iintro ⟨-, H⟩
  unfold txnReqPre kvReqPre
  icases H with (#H | ⟨#Hnr, H⟩)
  · ileft; iexact H
  · iright; iframe H Hnr

theorem comparesAt_nil : ⊢ comparesAt (GF := GF) [] [] := by
  unfold comparesAt
  iintro
  isplitl []
  · ipureintro; rfl
  imodintro
  iintro %i %p %m %h1 %h2
  simp at h1

theorem reqOpsAt_nil : ⊢ reqOpsAt (GF := GF) [] [] := by
  simp only [reqOpsAt]
  iintro
  itrivial

theorem comparesAt_snoc (ps : List Loc) (ms : List CmpModel) (p : Loc) (m : CmpModel) :
    comparesAt (GF := GF) ps ms ∗ ⌜p ≠ null⌝ ∗ compareAt p m ⊢ comparesAt (ps ++ [p]) (ms ++ [m]) := by
  unfold comparesAt
  iintro ⟨⟨%hl, #H⟩, %hp, #Hc⟩
  isplitl []
  · ipureintro; simp [hl]
  iapply pointwise_snoc (fun (p : Loc) (m : CmpModel) => iprop(⌜p ≠ null⌝ ∗ compareAt (GF := GF) p m))
    ps ms p m hl
  iframe #
  ipureintro; exact hp

theorem reqOpsAt_snoc : ∀ (ps : List Loc) (ops : List TxnOp) (p : Loc) (op : TxnOp),
    reqOpsAt (GF := GF) ps ops ∗ reqOpAt p op ⊢ reqOpsAt (ps ++ [p]) (ops ++ [op])
  | [], [], p, op => by
    simp only [List.nil_append, reqOpsAt]
    iintro ⟨-, H⟩
    iframe H
  | q :: ps, o :: ops, p, op => by
    simp only [List.cons_append, reqOpsAt]
    iintro ⟨⟨H1, H2⟩, H3⟩
    iframe H1
    iapply reqOpsAt_snoc ps ops p op
    iframe
  | [], _ :: _, _, _ => by
    simp only [reqOpsAt]
    iintro ⟨H, -⟩
    iexfalso
    iexact H
  | _ :: _, [], _, _ => by
    simp only [reqOpsAt]
    iintro ⟨H, -⟩
    iexfalso
    iexact H

end defs

end EtcdGrove
end Perennial
