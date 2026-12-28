/-
**A client of etcd's KV meets the recipes' transaction contract** (D48, 2026-10-26). Lean-first,
no Rocq counterpart.

`isEtcdTxnKVTodo_of_km`: `kv.Txn(context.TODO())` on a `*kv` of etcd's KV `γ.kv` (`isKv`, writes
delivered at most once), with the adapter's invariant (`kmInv γ`, `EtcdModelKV.lean`), returns a
builder whose `If`, `Then`, `Else` are the client's (`txn.If`, ...) and whose `Commit`, for an
`exactGets` transaction under `pfx`, returns `txnCommitResultTok` at the adapter's model
(`etcdModelOfKV γ`). The call is `txn.Commit.spec`'s with the adapter's update after the floor the
caller knows (`km_reached_lb`): a linearizable read-only transaction's read update
(`km_read_au`), a writing one's update fired once (`km_write_au`, its token the revision's). The
reply's state `σ`, a well-formed log's (`kvLogOk`), is one the client saw; its log is the old
proof's (`ServerKVTxn.lean`), whose pure lemmas carry over.

Premises beyond the get bridge's (`KMGet.lean`):
* `kmReachedAt γ (W64 1)`: the client saw a state of revision `1` or more. The contract's revision
  is positive (`0 < r`); etcd's starts at `1`, but the KV state's model starts anywhere, so a
  read at revision `0` would break it.
* `kmTxnUncoveredTodo api γ` covers the cases outside `kmCovered` for the original
  adapter. In particular a serializable read fires no update. A leased write needs
  the wider endpoint and revocable lease mode. The lock and election clients use
  `kv_txn_commit_km_mode` directly with those resources and only their four
  transaction shapes. They do not need the uncovered-cases premise.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.KMRes
public import Proof.go_etcd_io.etcd.client.v3.KMTxnDefs
public import Proof.go_etcd_io.etcd.client.v3.ServerKVTxn
public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV
public import Proof.go_etcd_io.etcd.client.v3.TxnPlain

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-! ## The commit -/

/-- **A transaction the spec's updates cover**: read-only and linearizable (a read update), or
writing and `kmFree` (a write's update, `checkTxn` passing). -/
def kmCovered (t : TxnModel) : Prop :=
  (txn.txnReadonly (txnWireOf t) = true ∧ t.linearizable = true) ∨
    (txn.txnReadonly (txnWireOf t) = false ∧ TxnModel.kmFree t)

/-- Use the ordinary write endpoint or the leased one, matching txn.Commit. -/
def kmCommitMode (api : Loc) (γ : KMNames) (t : TxnModel) : IProp GF :=
  iprop(⌜txn.txnReadonly (txnWireOf t) = true ∧ t.linearizable = true⌝ ∨
    (⌜txn.txnReadonly (txnWireOf t) = false⌝ ∗
      (⌜txn.txnPlainK (txnWireOf t)⌝ ∨
        (⌜γ.kv.lm = .revocable ∧ txnPlainL (txnWireOf t)⌝ ∗ client.isKvL api γ.kv none false))))

/-- **The write update a commit of `t` needs** (nothing if `t` only reads), after any changes seen. -/
def kmWrites (γ : KMNames) (t : TxnModel) : IProp GF :=
  iprop(⌜txn.txnReadonly (txnWireOf t) = false⌝ -∗ ∀ l0 : List (List mvcc.Change), monoListLbOwn γ.ch l0 -∗
    kvOpAu1 γ.kv (.txn (txnWireOf t)) (kmWriteQ γ l0 (.txn (txnWireOf t))))

/-- A read-only transaction needs none. -/
theorem kmWrites_ro (γ : KMNames) (t : TxnModel) (h : txn.txnReadonly (txnWireOf t) = true) :
    ⊢ kmWrites (GF := GF) γ t := by
  unfold kmWrites
  iintro %h'
  rw [h] at h'; cases h'

/-- Commit can return exact reads alongside writes. The success postcondition rules
out header-only replies and establishes lease validity at the transaction step. The adapter comes as what reading needs
(`kmReads`) and, for a writing transaction, its write update (`kmWrites`). -/
theorem kv_txn_commit_reads [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api tp : Loc) (addr : List GoString) (γ : KMNames) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (b : TxnBuild) (lo : w64) (pfx : GoString)
    (hp : TxnModel.plain b.model) (hu : b.model.Under pfx) (hx : ∀ o : OpFull,
      TxnOp.get o ∈ b.model.thenOps ++ b.model.elseOps → o.base.rev = W64 0 ∧ o.getExact)
    (hsz : txnSizeOk b.model) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        txnKvIs tp api ∗ isKv api γ.kv false ∗ kmReads γ ∗ kmWrites γ b.model ∗ kmReachedAt γ (W64 1) ∗
        etcdReached (EM := etcdModelOfKV γ) lo ∗ kmCommitMode api γ b.model }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        txnCommitResultTok (EM := etcdModelOfKV γ) pfx lo b.model resp err ∗
        (⌜err = GoInterface.nil⌝ ∨ ⌜err ≠ GoInterface.nil ∧ clientErr err⌝)) }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hkp, #Hkv, #Hinv, Hwr, #H1, #Hlo, Hmode⟩ HΦ
  -- the floor: changes the client saw, `lo` of them or more, and at least one
  imod km_reached_lb γ lo $$ Hlo with ⟨%l0, #Hl0, %Hll⟩
  iunfold kmReachedAt at H1
  icases H1 with ⟨%l1, #Hl1, %Hl1⟩
  ihave %Hc := mono_list_lb_valid γ.ch l0 l1 $$ Hl0 Hl1
  obtain ⟨lf, p0, p1, hlf⟩ := prefix_longer Hc
  ihave #Hlf : monoListLbOwn γ.ch lf $$ []
  · rcases hlf with rfl | rfl
    · iexact Hl0
    · iexact Hl1
  have hz1 : sint.Z (W64 1) = 1 := by word
  have hl0 := p0.length_le
  have hl1 := p1.length_le
  have hser := txnServedLocally_wire b.model
  iunfold kmCommitMode at Hmode
  icases Hmode with (%Hread | ⟨%hro, #Hw⟩)
  · -- read-only, linearizable: the read update after the floor
    obtain ⟨hro, hlin⟩ := Hread
    have hs : txn.txnServedLocally (txnWireOf b.model) = false := by rw [hser, hlin]; rfl
    ihave #Hau := kmReads_seen γ lf $$ [$Hinv $Hlf]
    ihave #HkvW := client.isKv_W api γ.kv none false $$ Hkv
    iapply (v3.txn.wp_Commit tp addr api γ.kv none false ci cd b (kmSeenQ γ lf)) $$ [Hlt Hobj]
    · iframe
      iframe #
      isplitl []
      · ipureintro; exact txnWireDepthOk_of_plain _ hp
      isplitl []
      · ipureintro; exact fun _ => KVOp.inWO_none _
      isplitl []; rotate_left
      · ipureintro; exact txnSizeOk_wireOf hsz
      simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
      iright; iright; ileft
      isplitl []
      · ipureintro; exact ⟨hro, hs⟩
      iunfold kvReadAu at Hau
      iunfold kvAu at Hau
      iexact Hau
    simp only [hro, hs, ↓reduceIte, Bool.false_eq_true]
    inext
    iintro %resp %err ⟨Hlt, Hout⟩
    iapply HΦ
    iframe Hlt
    icases Hout with (⟨%Herr, %m, %σ, #Hm, #HQ, %Hs, -⟩ | ⟨%Herr, #Hke, -⟩)
    · subst Herr
      iunfold kmSeenQ at HQ
      icases HQ with ⟨#Hlb, %Hpre⟩
      obtain ⟨hsucc, hrel, hrev, h63, hok, -⟩ := Hs
      have hrel := hrel.run fun _ => txnModelIn_wire_of_gets _ hx
      rw [srvRunTxn_km σ _ hp hok] at hsucc hrel
      have hrc := kvLogOk_rev σ hok
      have hlp := Hpre.length_le
      have hall := hro
      rw [txnReadonly_wire] at hall
      isplitl
      · iapply (km_result_nowrite γ lo pfx b.model resp m σ hp hu
          (fun o ho => (hx o ho).2) hok (by omega) h63 (fun _ => by omega)
          (srvRunTxn_ro_nil _ _ _ hp hall) hsucc hrel hrev) $$ [$Hm $Hlb]
      · ileft; ipureintro; rfl
    · iunfold kvErr at Hke
      icases Hke with ⟨%Hce, -, -⟩
      isplitl []
      · unfold txnCommitResultTok; ileft; ipureintro; exact Herr.1
      · iright; ipureintro; exact ⟨Herr.1, Hce⟩
  · -- writing, covered: the write's update after the floor
    iunfold kmWrites at Hwr
    ihave Hau := Hwr $$ %hro %lf Hlf
    ihave #HkvW := client.isKv_W api γ.kv none false $$ Hkv
    iapply (v3.txn.wp_Commit tp addr api γ.kv none false ci cd b
      (kmWriteQ γ lf (.txn (txnWireOf b.model)))) $$ [Hlt Hobj Hau]
    · iframe
      iframe #
      isplitl []
      · ipureintro; exact txnWireDepthOk_of_plain _ hp
      isplitl []
      · ipureintro; exact fun _ => KVOp.inWO_none _
      isplitl [Hau]; rotate_left
      · ipureintro; exact txnSizeOk_wireOf hsz
      simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
      iright; iright; iright
      iunfold kvOpAu1 at Hau
      iunfold kvAu1 at Hau
      icases Hw with (%Hk | ⟨%Hl, #Hwide⟩)
      · ileft
        iframe Hau
        ipureintro; exact ⟨hro, Hk⟩
      · iright
        iframe Hau Hwide
        ipureintro; exact ⟨hro, Hl⟩
    simp only [hro, ↓reduceIte, Bool.false_eq_true]
    inext
    iintro %resp %err ⟨Hlt, Hout⟩
    iapply HΦ
    iframe Hlt
    icases Hout with (⟨%Herr, %m, %σ, #Hm, HQ, %Hs, -⟩ | ⟨%Herr, #Hke, -⟩)
    · subst Herr
      iunfold kmWriteQ at HQ
      icases HQ with ⟨#Hlb2, #Hlb, %Hpre, Htok⟩
      obtain ⟨hsucc, hrel, hrev, h63, hok, hok2, hnr, hlease, -⟩ := Hs
      have hrel := hrel.run fun _ => txnModelIn_wire_of_gets _ hx
      have hok2 := hok2 trivial
      have hstep := kvOpStep_txn_success σ (txnWireOf b.model) m.succeeded hro hsucc hnr (hlease trivial)
      rw [srvRunTxn_km σ _ hp hok] at hsucc hrel hrev hstep hok2
      have hrc := kvLogOk_rev σ hok
      have hlen := (kvLogOk_log hok).2.2.2
      have hlp := Hpre.length_le
      have hg := fun o ho => (hx o ho).2
      isplitl
      · by_cases hcs : (txn.srvRunTxn (W64 (σ.log.length : Int)) (mvcc.stateAfter σ.log)
            b.model).2.1 = []
        · rw [hcs, KVState.commit_nil] at hrev
          iclear Htok Hlb2
          iapply (km_result_nowrite γ lo pfx b.model resp m σ hp hu
            hg hok (by omega) h63 (fun _ => by omega)
            hcs hsucc hrel hrev) $$ [$Hm $Hlb]
        · rw [KVState.commit_rev σ _ hcs, ← hlen] at hrev
          rw [← hstep] at hok2
          iapply (km_result_wrote γ lo pfx b.model resp m σ _ hp hu hg hok h63 (by omega)
            hcs hstep hok2 hsucc hrel hrev) $$ [$Hm $Hlb $Hlb2 $Htok]
      · ileft; ipureintro; rfl
    · iunfold kvErr at Hke
      icases Hke with ⟨%Hce, -, -⟩
      isplitl []
      · unfold txnCommitResultTok; ileft; ipureintro; exact Herr.1
      · iright; ipureintro; exact ⟨Herr.1, Hce⟩

/-- `kv_txn_commit_reads` from `kmInv`, for a transaction that keeps the application's property. -/
theorem kv_txn_commit_km_mode_ok [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api tp : Loc) (addr : List GoString) (γ : KMNames) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (b : TxnBuild) (lo : w64) (pfx : GoString)
    (hp : TxnModel.plain b.model) (hu : b.model.Under pfx) (hx : ∀ o : OpFull,
      TxnOp.get o ∈ b.model.thenOps ++ b.model.elseOps → o.base.rev = W64 0 ∧ o.getExact)
    (hsz : txnSizeOk b.model)
    (hkeep : txn.txnReadonly (txnWireOf b.model) = false → ∀ σ : KVState,
      KMStateOk σ → γ.W σ.changes → γ.W (kvOpStep (.txn (txnWireOf b.model)) σ).changes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        txnKvIs tp api ∗ isKv api γ.kv false ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗
        etcdReached (EM := etcdModelOfKV γ) lo ∗ kmCommitMode api γ b.model }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        txnCommitResultTok (EM := etcdModelOfKV γ) pfx lo b.model resp err ∗
        (⌜err = GoInterface.nil⌝ ∨ ⌜err ≠ GoInterface.nil ∧ clientErr err⌝)) }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hkp, #Hkv, #Hinv, #H1, #Hlo, Hmode⟩ HΦ
  ihave #Hr := kmReads_of_km γ $$ Hinv
  iapply (kv_txn_commit_reads api tp addr γ ci cd b lo pfx hp hu hx hsz) $$ [Hlt Hobj Hmode] HΦ
  iframe Pc Hlt Hobj Hkp Hkv Hr H1 Hlo Hmode
  unfold kmWrites
  iintro %hro %l0 #Hl0
  iapply km_write_au_ok γ l0 (.txn (txnWireOf b.model)) (hkeep hro) $$ [$Hinv $Hl0]

/-- `kv_txn_commit_km_mode_ok` for a transaction that keeps the application's property at any state. -/
theorem kv_txn_commit_km_mode [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api tp : Loc) (addr : List GoString) (γ : KMNames) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (b : TxnBuild) (lo : w64) (pfx : GoString)
    (hp : TxnModel.plain b.model) (hu : b.model.Under pfx) (hx : ∀ o : OpFull,
      TxnOp.get o ∈ b.model.thenOps ++ b.model.elseOps → o.base.rev = W64 0 ∧ o.getExact)
    (hsz : txnSizeOk b.model)
    (hkeep : txn.txnReadonly (txnWireOf b.model) = false → ∀ σ : KVState,
      γ.W σ.changes → γ.W (kvOpStep (.txn (txnWireOf b.model)) σ).changes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        txnKvIs tp api ∗ isKv api γ.kv false ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗
        etcdReached (EM := etcdModelOfKV γ) lo ∗ kmCommitMode api γ b.model }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        txnCommitResultTok (EM := etcdModelOfKV γ) pfx lo b.model resp err ∗
        (⌜err = GoInterface.nil⌝ ∨ ⌜err ≠ GoInterface.nil ∧ clientErr err⌝)) }} :=
  kv_txn_commit_km_mode_ok api tp addr γ ci cd b lo pfx hp hu hx hsz (fun h σ _ => hkeep h σ)

/-- **`Commit()` on a builder of a client of etcd's KV, at the adapter's model** (a covered
transaction, `kmCovered`): `txnCommitResultTok` from `etcdReached lo`, its error a client error.
Only a writing transaction needs to preserve the application's log invariant.
For a linearizable read, the read update suffices even if other writes are restricted. -/
theorem kv_txn_commit_km_of_keep [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api tp : Loc) (addr : List GoString) (γ : KMNames) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (b : TxnBuild) (lo : w64) (pfx : GoString)
    (hp : TxnModel.plain b.model) (hu : b.model.Under pfx) (hx : b.model.exactGets)
    (hk : kmCovered b.model) (hsz : txnSizeOk b.model)
    (hkeep : txn.txnReadonly (txnWireOf b.model) = false → ∀ σ : KVState,
      γ.W σ.changes → γ.W (kvOpStep (.txn (txnWireOf b.model)) σ).changes) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        txnKvIs tp api ∗ isKv api γ.kv false ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗
        etcdReached (EM := etcdModelOfKV γ) lo }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        txnCommitResultTok (EM := etcdModelOfKV γ) pfx lo b.model resp err ∗
        (⌜err = GoInterface.nil⌝ ∨ ⌜err ≠ GoInterface.nil ∧ clientErr err⌝)) }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hkp, #Hkv, #Hinv, #H1, #Hlo⟩ HΦ
  iapply (kv_txn_commit_km_mode api tp addr γ ci cd b lo pfx hp hu hx.1 hsz hkeep) $$ [Hlt Hobj] HΦ
  iframe Hlt Hobj Pc Hkp Hkv Hinv H1 Hlo
  iunfold kmCommitMode
  rcases hk with h | ⟨hro, hf⟩
  · ileft; ipureintro; exact h
  iright
  isplitl []
  · ipureintro; exact hro
  ileft; ipureintro
  exact txn.txnPlainK_of_plain _ (txnPlain_wire _ hp hx (kmFree_leaseFree _ hf))

/-- **`Commit()` on a builder of a client of etcd's KV, at the adapter's model** (a covered
transaction, `kmCovered`): `txnCommitResultTok` from `etcdReached lo`, its error a client error. -/
theorem kv_txn_commit_km [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api tp : Loc) (addr : List GoString) (γ : KMNames) [KMWritable γ] (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (b : TxnBuild) (lo : w64) (pfx : GoString)
    (hp : TxnModel.plain b.model) (hu : b.model.Under pfx) (hx : b.model.exactGets)
    (hk : kmCovered b.model) (hsz : txnSizeOk b.model) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        txnKvIs tp api ∗ isKv api γ.kv false ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗
        etcdReached (EM := etcdModelOfKV γ) lo }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (
        txnCommitResultTok (EM := etcdModelOfKV γ) pfx lo b.model resp err ∗
        (⌜err = GoInterface.nil⌝ ∨ ⌜err ≠ GoInterface.nil ∧ clientErr err⌝)) }} :=
  kv_txn_commit_km_of_keep api tp addr γ ci cd b lo pfx hp hu hx hk hsz
    (fun _ => KMWritable.keep _)

/-- **`Commit()` on a builder of a client of etcd's KV, any result** (`txnAnyResult`): a
read-only transaction with no update, a covered writing one with a write's update. -/
theorem kv_txn_commit_any_km [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api tp : Loc) (addr : List GoString) (γ : KMNames) [KMWritable γ]
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (b : TxnBuild)
    (hp : TxnModel.plain b.model) (hx : b.model.exactGets)
    (hk : txn.txnReadonly (txnWireOf b.model) = true ∨ TxnModel.kmFree b.model)
    (hsz : txnSizeOk b.model) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗
        txnKvIs tp api ∗ isKv api γ.kv false ∗ kmInv γ }}
      (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ ( txnAnyResult resp err) }} := by
  iintro %Φ ⟨#Pc, Hlt, Hobj, #Hkp, #Hkv, #Hinv⟩ HΦ
  imod (monoListLbOwn_nil (GF := GF) (A := List mvcc.Change) γ.ch) with #H0
  ihave Hupd : iprop(∃ Q : KVState → IProp GF,
      ⌜txn.txnReadonly (txnWireOf b.model) = true ∧ Q = fun _ => iprop(True)⌝ ∨
        (⌜txn.txnReadonly (txnWireOf b.model) = true ∧
          txn.txnServedLocally (txnWireOf b.model) = false⌝ ∗
          □ AU <{ ∃∃ (σ : KVState), etcdKV γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ.kv σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) ∨
        (⌜txn.txnReadonly (txnWireOf b.model) = false ∧ txn.txnPlainK (txnWireOf b.model)⌝ ∗
          AU <{ ∃∃ (σ : KVState), etcdKV γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ.kv (kvOpStep (.txn (txnWireOf b.model)) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>) ∨
        (⌜txn.txnReadonly (txnWireOf b.model) = false ∧ γ.kv.lm = .revocable ∧
            txnPlainL (txnWireOf b.model)⌝ ∗
            client.isKvL api γ.kv none false ∗
          AU <{ ∃∃ (σ : KVState), etcdKV γ.kv σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
            <{ etcdKV γ.kv (kvOpStep (.txn (txnWireOf b.model)) σ) ∗ ⌜kvRoom σ⌝, COMM Q σ }>)) $$ []
  · cases hro : txn.txnReadonly (txnWireOf b.model)
    · have hf : TxnModel.kmFree b.model := by
        rcases hk with h | h
        · rw [hro] at h; cases h
        · exact h
      ihave Hau := km_write_au γ [] (.txn (txnWireOf b.model)) (KMWritable.keep _) $$ [$Hinv $H0]
      iexists (kmWriteQ γ [] (.txn (txnWireOf b.model)))
      iright; iright; ileft
      isplitl []
      · ipureintro
        exact ⟨rfl, txn.txnPlainK_of_plain _ (txnPlain_wire _ hp hx (kmFree_leaseFree _ hf))⟩
      iunfold kvOpAu1 at Hau
      iunfold kvAu1 at Hau
      iexact Hau
    · iexists (fun _ => iprop(True))
      ileft; ipureintro; exact ⟨rfl, rfl⟩
  icases Hupd with ⟨%Q, Hu⟩
  ihave #HkvW := client.isKv_W api γ.kv none false $$ Hkv
  iapply (v3.txn.wp_Commit tp addr api γ.kv none false ci cd b Q) $$ [Hlt Hobj Hu]
  · simp only [intuitionisticallyIf, Bool.false_eq_true, ↓reduceIte]
    iframe Hlt
    iframe
    iframe #
    isplitl []
    · ipureintro; exact txnWireDepthOk_of_plain _ hp
    isplitl []
    · ipureintro; exact fun _ => KVOp.inWO_none _
    ipureintro; exact txnSizeOk_wireOf hsz
  inext
  iintro %resp %err ⟨Hlt, Hout⟩
  iapply HΦ
  iframe Hlt
  unfold txnAnyResult
  icases Hout with (⟨%Herr, %m, %σ, #Hm, -⟩ | ⟨%Herr, -⟩)
  · iright
    isplitl []
    · ipureintro; exact Herr
    iunfold txnRespMsg at Hm
    icases Hm with ⟨%Hrn, %h, %sl, %ps, #Hh, -, #Hok, -⟩
    iexists h, m.succeeded
    iframe Hh Hok
  · ileft; ipureintro; exact Herr.1

/-! ## The bridge -/

/-- **The transactions the spec's updates do not cover, their `Commit()`** (a premise,
persistent; see the file header): for a builder of `api` whose `exactGets` transaction is not
`kmCovered` (read-only and serializable, or writing with a lease or an `IgnoreValue` put),
`txnCommitResultTok` from `etcdReached lo` under a prefix, with a client error; and, for a writing
one, `txnAnyResult`. -/
def kmTxnUncoveredTodo (api : Loc) (γ : KMNames) [KMWritable γ] : IProp GF :=
  iprop(□ ∀ (tp : Loc) (addr : List GoString) (ci : GoInterfaceOk)
      (cd : context.ContextDesc (IProp GF)) (b : TxnBuild),
    ⌜TxnModel.plain b.model ∧ b.model.exactGets ∧ ¬ kmCovered b.model⌝ -∗ txnKvIs tp api -∗
    ((□ ∀ (lo : w64) (pfx : GoString), ⌜b.model.Under pfx⌝ -∗
      {{ levelTok 0 ∗ txnObjAt tp addr ci cd b ∗ etcdReached (EM := etcdModelOfKV γ) lo }}
        (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (txnCommitResultTok (EM := etcdModelOfKV γ) pfx lo b.model resp err ∗
          (⌜err = GoInterface.nil⌝ ∨ ⌜err ≠ GoInterface.nil ∧ clientErr err⌝)) }}) ∗
     (⌜txn.txnReadonly (txnWireOf b.model) = false⌝ -∗
      {{ levelTok 0 ∗ txnObjAt tp addr ci cd b }}
        (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ (txnAnyResult resp err) }})))

instance kmTxnUncoveredTodo_persistent (api : Loc) (γ : KMNames) [KMWritable γ] :
    Persistent (kmTxnUncoveredTodo (GF := GF) api γ) := by
  unfold kmTxnUncoveredTodo; infer_instance

/-- **A client of etcd's KV meets the recipes' transaction contract** (`isEtcdTxnKVTodo`) at the
adapter's model (see the file header). Premises: that `errors.As` can take
`*rpctypes.EtcdError` (`hAs`), that the client's errors are client errors as `errors.Is` sees
them (`clientErrsIs`), a state of revision `1` seen (`kmReachedAt γ (W64 1)`), and the uncovered
transactions' commits (`kmTxnUncoveredTodo`). -/
theorem isEtcdTxnKVTodo_of_km [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (api : Loc) (γ : KMNames) [KMWritable γ] (pfx : GoString)
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ isKv api γ.kv false ∗
        kmInv γ ∗ kmReachedAt γ (W64 1) ∗ clientErrsIs ∗ kmTxnUncoveredTodo api γ ⊢
      isEtcdTxnKVTodo (EM := etcdModelOfKV γ) (kvIfaceOf api) pfx := by
  iintro ⟨#Pc, #Hkv, #Hinv, #H1, #Hcei, #Hun⟩
  ihave ⟨%addr, #Hko⟩ := isKv_kvObjAt api γ.kv false $$ Hkv
  unfold isEtcdTxnKVTodo
  iintro !> %Φ !> - HΦ
  imod (todo_ctx (GF := GF) hAs) with ⟨%cd, #Hctx, #Hce⟩
  iapply (v3.kv.wp_Txn api addr todoCtxVal cd) $$ []
  · iframe #
  inext
  iintro %t ⟨%tp, %Ht, Hobj, #Htk⟩
  subst Ht
  iapply HΦ $$ %(txnIfaceOf tp)
  iexists (txnB tp addr cd)
  -- the commit at a floor, for both commit triples
  have hcommit : ∀ (b : TxnBuild) (lo : w64), b.model.Under pfx → b.model.exactGets →
      txnSizeOk b.model →
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ txnKvIs tp api ∗
        isKv api γ.kv false ∗ kmInv γ ∗ kmReachedAt γ (W64 1) ∗ kmTxnUncoveredTodo api γ ⊢
      {{ levelTok 0 ∗ txnB tp addr cd b ∗ etcdReached (EM := etcdModelOfKV γ) lo }}
        (App (Val #(methods (txnIfaceOf tp).ty go!"Commit" (txnIfaceOf tp).v)) (Val #()))
      {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
          txnCommitResultTok (EM := etcdModelOfKV γ) pfx lo b.model resp err ∗
          (⌜err = GoInterface.nil⌝ ∨ ⌜err ≠ GoInterface.nil ∧ clientErr err⌝) }} := by
    intro b lo hu hx hsz
    iintro ⟨#Pc, #Htk, #Hkv, #Hinv, #H1, #Hun⟩ !> %Φ ⟨Hlt, HB, #Hlo⟩ HΦ
    iunfold txnB at HB
    icases HB with ⟨Hobj, %hp⟩
    by_cases hk : kmCovered b.model
    · iapply (kv_txn_commit_km api tp addr γ todoCtxVal cd b lo pfx hp hu hx hk hsz) $$ [Hlt Hobj] HΦ
      iframe
      iframe #
    · iunfold kmTxnUncoveredTodo at Hun
      ihave ⟨#Ht, -⟩ := Hun $$ %tp %addr %todoCtxVal %cd %b %(⟨hp, hx, hk⟩) Htk
      ihave #Ht' := Ht $$ %lo %pfx %hu
      iapply Ht' $$ [Hlt Hobj] HΦ
      iframe Hlt Hobj Hlo
  isplitl [Hobj]
  · unfold txnB
    iframe
    ipureintro
    exact ⟨fun _ h => by simp [TxnBuild.empty, TxnModel.empty] at h,
      fun _ h => by simp [TxnBuild.empty, TxnModel.empty] at h⟩
  isplitl []
  · unfold txnBuilderSpecX
    isplitl []
    · iintro !> %b %sl %ms %Φ' !> ⟨HB, Hc, %hf⟩ HΦ'
      iunfold txnB at HB
      icases HB with ⟨Hobj, %hp⟩
      iapply (v3.txn.wp_If tp addr todoCtxVal cd b sl ms) $$ [Hobj Hc]
      · iframe; iframe #; ipureintro; exact hf
      inext
      iintro Hobj
      iapply HΦ'
      unfold txnB
      iframe
      ipureintro; exact hp
    isplitl []
    · iintro !> %b %sl %os %ops %Φ' !> ⟨HB, Hos, %hf⟩ HΦ'
      iunfold txnB at HB
      icases HB with ⟨Hobj, %hp⟩
      iapply (v3.txn.wp_Then_plain tp addr todoCtxVal cd b sl os ops) $$ [Hobj Hos]
      · iframe; iframe #; ipureintro; exact hf
      inext
      iintro Hobj
      iapply HΦ'
      unfold txnB
      iframe
      ipureintro
      have h2 := plain_append_ops os ops hf.1
      exact ⟨fun op h => by
        rcases List.mem_append.1 h with h | h
        · exact hp.1 op h
        · exact h2 op h, hp.2⟩
    isplitl []
    · iintro !> %b %sl %os %ops %Φ' !> ⟨HB, Hos, %hf⟩ HΦ'
      iunfold txnB at HB
      icases HB with ⟨Hobj, %hp⟩
      iapply (v3.txn.wp_Else_plain tp addr todoCtxVal cd b sl os ops) $$ [Hobj Hos]
      · iframe; iframe #; ipureintro; exact hf
      inext
      iintro Hobj
      iapply HΦ'
      unfold txnB
      iframe
      ipureintro
      have h2 := plain_append_ops os ops hf.1
      exact ⟨hp.1, fun op h => by
        rcases List.mem_append.1 h with h | h
        · exact hp.2 op h
        · exact h2 op h⟩
    isplitl []
    · iintro !> %b %lo %Φ' !> ⟨Hlt, HB, #Hlo, %hux⟩ HΦ'
      iapply (hcommit b lo hux.1 hux.2.1 hux.2.2) $$ [$Pc $Htk $Hkv $Hinv $H1 $Hun] [Hlt HB]
      · iframe; iframe #
      inext
      iintro %resp %err ⟨Hlt, Hr, -⟩
      iapply HΦ'
      iframe Hlt
      iexact Hr
    · iintro !> %b %Φ' !> ⟨Hlt, HB, %hxs⟩ HΦ'
      obtain ⟨hx, hsz⟩ := hxs
      iunfold txnB at HB
      icases HB with ⟨Hobj, %hp⟩
      by_cases hk : txn.txnReadonly (txnWireOf b.model) = true ∨ TxnModel.kmFree b.model
      · iapply (kv_txn_commit_any_km api tp addr γ todoCtxVal cd b hp hx hk hsz) $$ [Hlt Hobj] HΦ'
        iframe
        iframe #
      · -- a writing transaction with a lease or an `IgnoreValue` put: the premise
        have hk1 : txn.txnReadonly (txnWireOf b.model) = false := by
          cases h : txn.txnReadonly (txnWireOf b.model)
          · rfl
          · exact absurd (Or.inl h) hk
        have hk2 : ¬ kmCovered b.model := by
          rintro (⟨h, -⟩ | ⟨-, h⟩)
          · rw [hk1] at h; cases h
          · exact hk (Or.inr h)
        iunfold kmTxnUncoveredTodo at Hun
        ihave ⟨-, #Ht⟩ := Hun $$ %tp %addr %todoCtxVal %cd %b %(⟨hp, hx, hk2⟩) Htk
        iapply Ht $$ %hk1 [Hlt Hobj] HΦ'
        iframe Hlt Hobj
  · unfold txnCommitErrTodo
    iintro !> %b %lo %Φ' !> ⟨Hlt, HB, #Hlo, %hux⟩ HΦ'
    iapply (hcommit b lo hux.1 hux.2.1 hux.2.2) $$ [$Pc $Htk $Hkv $Hinv $H1 $Hun] [Hlt HB]
    · iframe; iframe #
    inext
    iintro %resp %err ⟨Hlt, Hr, Herr⟩
    iapply HΦ'
    iframe Hlt
    iframe Hr
    icases Herr with (%He | %He)
    · ileft; ipureintro; exact He
    · iright
      iunfold clientErrsIs at Hcei
      iapply Hcei $$ %err %He.2

end proofs

end client
end EtcdGrove
end Perennial
