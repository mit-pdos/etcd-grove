/- Lean-first (no Rocq counterpart).

# The kv client machine's update through the namespace wrapper (etcd-grove#100, 2026-12-19)

`NodeUpd.lean` at the far side's state under the namespace, `kvSysNs γk gstOfNs` (the cluster's KV state `σ`,
every key under `nsPfx`, abstracted by the view `gstOfNs σ = gstOf (viewSt nsPfx σ)`): a slot's `lin` turned
into the update `call_ns` takes (`callUpdNs`: the atomic updates at the prefixed requests the view sends), and
the call's result back into the answer.

- **A write** (`lin_opAuNs`): `lin` committed at the server's step of the prefixed operation (`opOfNs`), which
  at a store under the namespace is the model's step at the view (`opOfNs_state`: the prefixed put, delete or
  transaction steps the store as the plain one steps the view, `viewOf_put`, `viewOf_del`, `viewOf_txn`) and
  keeps every key under the namespace.
- **A read** (`lin_readAuNs`), **a refused transaction** (`lin_stayNs`), **the answer** (`node_answerNs`): as
  `NodeUpd.lean`'s, at `kvSysNs`.
- The call's result `nodeRQNs` carries `NsKeys σ` of the state the update fired at.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NodeUpd
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsShares
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsCallDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnCheck
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.NsTxnGen

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove EtcdGrove.etcd_txnlin EtcdGrove.etcd_dist
open go_etcd_io.etcd.server.v3.etcdserver mvcc
open github_com.mit_pdos.etcd_grove.examples.lib.remote Net

/-! ## The prefixed operation's step -/

section pure
variable [GooseExts]

mutual
theorem pathLeaseOk_pfx (p : GoString) (hp : PfxGood p) (s0 : List EtcdKv) (L : List w64) :
    ∀ op : TxnOp, txn.PathLeaseOk (s0.map (EtcdKv.pk p)) L (op.pfx p) ↔ txn.PathLeaseOk s0 L op
  | .put _ _ _ => Iff.rfl
  | .putIgnVal _ (some _) => Iff.rfl
  | .putIgnVal _ none => Iff.rfl
  | .putKeep _ _ => Iff.rfl
  | .get _ => Iff.rfl
  | .delete _ => Iff.rfl
  | .txn cs ts es => by
    simp only [TxnOp.pfx, txn.PathLeaseOk]
    rw [cmpsAll_pfx p hp s0 cs]
    cases cs.all (cmpHolds s0)
    · exact pathsLeaseOk_pfx p hp s0 L es
    · exact pathsLeaseOk_pfx p hp s0 L ts
theorem pathsLeaseOk_pfx (p : GoString) (hp : PfxGood p) (s0 : List EtcdKv) (L : List w64) :
    ∀ ops : List TxnOp,
      txn.PathsLeaseOk (s0.map (EtcdKv.pk p)) L (TxnOp.pfxL p ops) ↔ txn.PathsLeaseOk s0 L ops
  | [] => Iff.rfl
  | op :: ops => by
    simp only [TxnOp.pfxL, txn.PathsLeaseOk]
    rw [pathLeaseOk_pfx p hp s0 L op, pathsLeaseOk_pfx p hp s0 L ops]
end

/-- **A prefixed transaction steps a store as the transaction steps its view.** -/
theorem viewOf_txn {p : GoString} (hp : PfxGood p) {σ σv : KVState} (h : ViewOf p σ σv) (t : TxnModel) :
    ViewOf p (kvOpStep (.txn (t.pfx p)) σ) (kvOpStep (.txn t) σv) := by
  have hk := h.1
  have hr := h.2.1
  have hl := h.2.2
  simp only [kvOpStep]
  rw [hk, hl, txnOk_pfx p hp, branch_pfx, pathsIgnOk_pfx p hp, pathsLeaseOk_pfx p hp, hr,
    srvRunTxn_pfx p hp]
  split
  · exact viewOf_commit h _
  · exact h

/-- **The server's operation of a write input through the wrapper**: `opOfM`'s, prefixed. -/
def opOfNs (m : InM) : KVOp :=
  if m.kind = W64 1 then .put (putWireOf ((opPutModel m.key m.val (putOptsM m.ign)).pfx nsPfx))
  else if m.kind = W64 2 then .deleteRange (deleteWireOf ((opDeleteModel m.key (delOptsM m.end_)).pfx nsPfx))
  else .txn (txnWireOf ((txnOfIn m).pfx nsPfx))

theorem opOfNs_view (m : InM) (σ : KVState) (hns : NsKeys σ) :
    ViewOf nsPfx (kvOpStep (opOfNs m) σ) (kvOpStep (opOfM m) (viewSt nsPfx σ)) := by
  have hv := viewOf_viewSt nsPfx σ hns
  unfold opOfNs opOfM
  split
  · rw [putWireOf_pfx]; exact viewOf_put hv _
  split
  · rw [deleteWireOf_pfx]; exact viewOf_del pfxGood_nsPfx hv _
  · rw [txnWireOf_pfx]; exact viewOf_txn pfxGood_nsPfx hv _

/-- **The server's step of a write through the wrapper is the model's at the view**, and keeps every key
under the namespace. -/
theorem opOfNs_state (m : InM) (hg : GenIn m) (hk0 : m.kind ≠ W64 0)
    (hr : m.kind = W64 3 → client.txnRefusal (txW m) = none) (σ : KVState) (hns : NsKeys σ)
    (hgood : GoodSt (gstOfNs σ)) :
    gstOfNs (kvOpStep (opOfNs m) σ) = (mrunL m (gstOfNs σ)).1 ∧ NsKeys (kvOpStep (opOfNs m) σ) := by
  have hv := opOfNs_view m σ hns
  refine ⟨?_, hv.keys⟩
  unfold gstOfNs
  rw [gstOf_viewOf hv]
  exact opOfM_state m hg hk0 hr (viewSt nsPfx σ) hgood

theorem txnW_ns (m : InM) : txnWireOf ((txnOfIn m).pfx nsPfx) = (txW m).pfx nsPfx :=
  txnWireOf_pfx nsPfx (txnOfIn m)

theorem txnRefusal_ns (m : InM) (hg : GenIn m) (hk : m.kind = W64 3) :
    client.txnRefusal (txnWireOf ((txnOfIn m).pfx nsPfx)) = client.txnRefusal (txW m) := by
  rw [txnW_ns]
  exact txnRefusal_pfx nsPfx pfxGood_nsPfx (txW m) (genIn_txn_ns m hg hk).1

end pure

/-! ## The far side's updates -/

section upd
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]
variable [π : NetProtoGS] [ρ : RemoteGS]
variable {G : InM → Prop}

/-- The far side's store under the namespace, at the view. -/
abbrev sysNs (γk : KVNames) : GSt → IProp GF := kvSysNs (Gg := hG.goose_globalGS) γk gstOfNs

/-- **A call's result through the wrapper** (see the file header). -/
def nodeRQNs (γk : KVNames) (x : VIn G) (Φ : VOut → IProp GF) (σ : KVState) : IProp GF :=
  iprop(ansFor (Gg := hG.goose_globalGS) (kvR (GF := GF) G (sysNs γk) kvEop) x (gstOfNs σ) Φ ∗
    ⌜kvGood (gstOfNs σ) ∧ NsKeys σ⌝)

instance nodeRQNs_persistent (γk : KVNames) (x : VIn G) (Φ : VOut → IProp GF) (σ : KVState) :
    Persistent (nodeRQNs γk x Φ σ) := by
  unfold nodeRQNs; infer_instance

/-- **A write's update through the wrapper** (see the file header). -/
theorem lin_opAuNs (γk : KVNames) (x : VIn G) (Φ : VOut → IProp GF)
    (hk0 : x.1.kind ≠ W64 0) (hr : x.1.kind = W64 3 → client.txnRefusal (txW x.1) = none) :
    lin (Gg := hG.goose_globalGS) (kvR (GF := GF) G (sysNs γk) kvEop) x Φ ⊢
      kvOpAu1 γk (opOfNs x.1) (nodeRQNs γk x Φ) := by
  unfold kvOpAu1 kvAu1 lin
  simp only [kvR]
  rw [kvEop_mask]
  iintro HL
  iauintro
  unfold atomic_acc
  ihave HL := aupd_aacc $$ HL
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HL
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  imod HL with ⟨%st, ⟨Hs, %hg⟩, HL⟩
  iunfold sysNs at Hs
  iunfold kvSysNs at Hs
  icases Hs with ⟨%σ, Hσ, %hst⟩
  obtain ⟨hns, hst⟩ := hst
  subst hst
  imodintro
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    icases HL with ⟨HL, -⟩
    iapply HL
    isplitl [Hσ]
    · iunfold sysNs
      iunfold kvSysNs
      iexists σ
      iframe Hσ
      ipureintro; exact ⟨hns, rfl⟩
    · ipureintro; exact hg
  · iintro ⟨Hσ, %hroom⟩
    icases HL with ⟨-, HL⟩
    obtain ⟨hs, hns'⟩ := opOfNs_state x.1 x.2.1 hk0 hr σ hns hg.1
    have hg' : kvGood (mrunL x.1 (gstOfNs σ)).1 := mrunL_kvGood x.1 x.2.1 _ hg
    imod HL $$ [Hσ] with #HA
    · isplitl [Hσ]
      · iunfold sysNs
        iunfold kvSysNs
        iexists (kvOpStep (opOfNs x.1) σ)
        iframe Hσ
        ipureintro; exact ⟨hns', hs⟩
      · ipureintro; exact hg'
    imodintro
    iunfold nodeRQNs
    simp only [kvR]
    iframe HA
    ipureintro; exact ⟨hg, hns⟩

/-- **A read's update through the wrapper** (`lin_readAu` at `kvSysNs`). -/
theorem lin_readAuNs (γk : KVNames) (x : VIn G) (Φ : VOut → IProp GF) (hrd : isWriteK x.1 = false) :
    lin (Gg := hG.goose_globalGS) (kvR (GF := GF) G (sysNs γk) kvEop) x Φ ⊢
      AU <{ ∃∃ (σ : KVState), etcdKV γk σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
        <{ etcdKV γk σ ∗ ⌜kvRoom σ⌝, COMM □ nodeRQNs γk x Φ σ }> := by
  unfold lin
  simp only [kvR]
  rw [kvEop_mask]
  iintro HL
  iauintro
  unfold atomic_acc
  ihave HL := aupd_aacc $$ HL
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at HL
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  imod HL with ⟨%st, ⟨Hs, %hg⟩, HL⟩
  iunfold sysNs at Hs
  iunfold kvSysNs at Hs
  icases Hs with ⟨%σ, Hσ, %hst⟩
  obtain ⟨hns, hst⟩ := hst
  subst hst
  imodintro
  iexists σ
  iframe Hσ
  isplit
  · iintro Hσ
    icases HL with ⟨HL, -⟩
    iapply HL
    isplitl [Hσ]
    · iunfold sysNs
      iunfold kvSysNs
      iexists σ
      iframe Hσ
      ipureintro; exact ⟨hns, rfl⟩
    · ipureintro; exact hg
  · iintro ⟨Hσ, %-⟩
    icases HL with ⟨-, HL⟩
    have hs : (kvB.step x.1 (gstOfNs σ)).1 = gstOfNs σ := mrunL_read x.1 _ hrd
    imod HL $$ [Hσ] with #HA
    · rw [hs]
      isplitl [Hσ]
      · iunfold sysNs
        iunfold kvSysNs
        iexists σ
        iframe Hσ
        ipureintro; exact ⟨hns, rfl⟩
      · ipureintro; exact hg
    imodintro
    imodintro
    iunfold nodeRQNs
    simp only [kvR]
    iframe HA
    ipureintro; exact ⟨hg, hns⟩

/-- **An input that leaves every store** (`lin_stay` at `kvSysNs`). -/
theorem lin_stayNs (γk : KVNames) (x : VIn G) (Φ : VOut → IProp GF) (hst : ∀ st, (mrunL x.1 st).1 = st) :
    lin (Gg := hG.goose_globalGS) (kvR (GF := GF) G (sysNs γk) kvEop) x Φ ⊢
      |={⊤ \ (kvR (GF := GF) G (sysNs γk) kvEop).Eop}=> ∃ st,
        ansFor (Gg := hG.goose_globalGS) (kvR (GF := GF) G (sysNs γk) kvEop) x st Φ ∗ ⌜kvGood st⌝ := by
  iintro HL
  ihave HL := lin_acc (Gg := hG.goose_globalGS) (kvR (GF := GF) G (sysNs γk) kvEop) x Φ $$ HL
  imod HL with ⟨%st, Hs, HL⟩
  icases HL with ⟨-, HL⟩
  have hs : ((kvR (GF := GF) G (sysNs γk) kvEop).B.step
      ((kvR (GF := GF) G (sysNs γk) kvEop).mi x) st).1 = st := hst st
  isimp only [kvR] at Hs
  icases Hs with ⟨Hs, %hg⟩
  imod HL $$ [Hs] with #HA
  · rw [hs]
    simp only [kvR]
    iframe Hs
    ipureintro; exact hg
  imodintro
  iexists st
  iframe HA
  ipureintro; exact hg

/-- **A call's answer** (`node_answer` at `kvSysNs`). -/
theorem node_answerNs (γk : KVNames) (x : VIn G) (Φ : VOut → IProp GF)
    (st : GSt) (y : Output) (ym : OutM) (hg : kvGood st) (ho : outOkAt x.1 st ym)
    (hs : outShape x.1 ym) :
    ansFor (Gg := hG.goose_globalGS) (kvR (GF := GF) G (sysNs γk) kvEop) x st Φ -∗ outOwn y ym -∗
      |={⊤}=> ∃ o, (kvR (GF := GF) G (sysNs γk) kvEop).ovAt (boxOut y) o ∗ Φ o := by
  have herr : ym.err = false := by
    unfold outOkAt outEqualL at ho
    by_cases h : ym.err = true
    · rw [if_pos (Or.inl h)] at ho; cases ho
    · simpa using h
  let o : VOut := ⟨ym, herr, outBytes_lt x.1 x.2.1 st hg ym ho hs⟩
  iintro #HA #Hy
  iapply fupd_mask_mono (E1 := ⊤ \ (kvR (GF := GF) G (sysNs γk) kvEop).Eop) CoPset.subseteq_top
  iunfold ansFor at HA
  icases HA with #HA
  imod HA $$ %o %ho with HΦ
  imodintro
  iexists o
  iframe HΦ
  simp only [kvR]
  iexists y
  iframe Hy
  ipureintro; rfl

/-! ## `call_ns`'s updates and results, by kind -/

/-- A write's update through the wrapper (`kvOpAu1` of `opOfNs`) is `call_ns`'s. -/
theorem callUpdNs_write (γk : KVNames) (m : InM) (Q : KVState → IProp GF) (hg : GenIn m)
    (hk0 : m.kind ≠ W64 0)
    (h3 : m.kind = W64 3 → txn.txnReadonly (txW m) = false ∧ txn.txnPlainK (txW m)) :
    kvOpAu1 γk (opOfNs m) Q ⊢ callUpdNs γk m Q := by
  rcases genIn_kinds m hg with hk | hk | hk | hk
  · exact absurd hk hk0
  · unfold opOfNs callUpdNs kvOpAu1 kvAu1
    rw [if_pos hk, if_neg hk0, if_pos hk]
  · unfold opOfNs callUpdNs kvOpAu1 kvAu1
    rw [if_neg (by rw [hk]; decide), if_pos hk, if_neg hk0, if_neg (by rw [hk]; decide), if_pos hk]
  · unfold opOfNs callUpdNs kvOpAu1 kvAu1 txnUpd
    rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg hk0,
      if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    have h := h3 hk
    iintro H
    iright
    iright
    iright
    isplitr
    · ipureintro
      rw [txnW_ns, txnReadonly_pfx, txnPlainK_pfx]
      exact h
    iexact H

/-- A read's persistent update is `call_ns`'s. -/
theorem callUpdNs_read (γk : KVNames) (m : InM) (Q : KVState → IProp GF)
    (hrd : m.kind = W64 0 ∨
      (m.kind = W64 3 ∧ txn.txnReadonly (txW m) = true ∧ txn.txnSerializable (txW m) = false)) :
    kvReadAu γk Q ⊢ callUpdNs γk m Q := by
  unfold kvReadAu kvAu callUpdNs
  rcases hrd with hk | ⟨hk, hro, hser⟩
  · rw [if_pos hk]
    iintro #H
    imodintro
    iright
    iexact H
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    unfold txnUpd
    iintro #H
    iright
    iright
    ileft
    isplitr
    · ipureintro
      rw [txnW_ns, txnReadonly_pfx, txnSerializable_pfx]
      exact ⟨hro, hser⟩
    iexact H

/-- A transaction the handler's check refuses takes any `Q` through the wrapper (no update fires). -/
theorem callUpdNs_ref (γk : KVNames) (m : InM) (Q : KVState → IProp GF) (hg : GenIn m)
    (hs : staticRef m) :
    ⊢ callUpdNs (GF := GF) γk m Q := by
  unfold callUpdNs
  rw [if_neg (by rw [hs.1]; decide), if_neg (by rw [hs.1]; decide), if_neg (by rw [hs.1]; decide)]
  unfold txnUpd
  ileft
  ipureintro
  rw [txnRefusal_ns m hg hs.1]
  exact hs.2

/-- A read's result through the wrapper is its persistent `Q`. -/
theorem callResNs_read (m : InM) (Q : KVState → IProp GF) (σ : KVState)
    (hrd : m.kind = W64 0 ∨
      (m.kind = W64 3 ∧ txn.txnReadonly (txW m) = true ∧ txn.txnSerializable (txW m) = false)) :
    callResNs (GF := GF) m Q σ ⊢ □ Q σ := by
  unfold callResNs
  rcases hrd with hk | ⟨hk, hro, hser⟩
  · rw [if_pos hk]
  · rw [if_neg (by rw [hk]; decide), if_neg (by rw [hk]; decide)]
    unfold txnResAt
    rw [txnW_ns, txnReadonly_pfx, txnSerializable_pfx, if_pos hro, if_neg (by rw [hser]; decide)]

/-- A write's result through the wrapper is its `Q`. -/
theorem callResNs_write (m : InM) (Q : KVState → IProp GF) (σ : KVState) (hg : GenIn m)
    (hk0 : m.kind ≠ W64 0) (h3 : m.kind = W64 3 → txn.txnReadonly (txW m) = false) :
    callResNs (GF := GF) m Q σ ⊢ Q σ := by
  unfold callResNs
  rw [if_neg hk0]
  rcases genIn_kinds m hg with hk | hk | hk | hk
  · exact absurd hk hk0
  · rw [if_pos (Or.inl hk)]
  · rw [if_pos (Or.inr hk)]
  · rw [if_neg (by rw [hk]; decide)]
    unfold txnResAt
    rw [txnW_ns, txnReadonly_pfx, if_neg (by rw [h3 hk]; decide)]

/-- A refused transaction's call through the wrapper, given `Q` false, cannot have fired an update. -/
theorem callResNs_false (m : InM) (σ : KVState) (hs : staticRef m)
    (hser : txn.txnSerializable (txW m) = false) :
    callResNs (GF := GF) m (fun _ => iprop(False)) σ ⊢ False := by
  unfold callResNs
  rw [if_neg (by rw [hs.1]; decide), if_neg (by rw [hs.1]; decide)]
  unfold txnResAt
  rw [txnW_ns, txnReadonly_pfx, txnSerializable_pfx]
  by_cases hro : txn.txnReadonly (txW m) = true
  · rw [if_pos hro, if_neg (by rw [hser]; decide)]
    iintro #H
    iexact H
  · rw [if_neg hro]

end upd

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
