/-
The writer and batch lock with bbolt's bucket generations retained across a
key deletion. The ordinary specs hide them in ownWTx. The restore callback
keeps them fixed to continue using its bucket handle.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.backend
open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [go.Semantics]

abbrev writerG (G : GoString → Nat) (tx : Loc) (nm : DBNames) (C S : Data) : IProp GF :=
  iprop(ownWTxG tx nm C S G ∗ wTxWr tx nm)

/-- btW with either the ordinary writer or a writer of fixed generations. -/
def btWWith (A : Loc → DBNames → Data → Data → IProp GF) (t : Loc) (st : BSess) : IProp GF :=
  iprop(txFOf t ↦ st.tx ∗ pendOf t ↦ st.pend ∗ A st.tx st.nm st.C st.S)

/-- batchLocked abstracts the generations under the physical state. Only the
writer predicate differs here. A := ownWTx recovers batchLocked by reduction. -/
def batchLockedWith (A : Loc → DBNames → Data → Data → IProp GF)
    (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (c : Bool := false) : IProp GF :=
  iprop(∃ (t db : Loc), bF go!"batchTx" b ↦□ t ∗ sync.ownMutex γ.mu (muOf t) ∗
    (∃ hk : GoFunc,
      txFOf t ↦ st.tx ∗ pendOf t ↦ st.pend ∗ delOf t ↦ st.ndel ∗ ownWB (wbOf t) st.W ∗
      bF go!"txPostLockInsideApplyHook" b ↦ hk ∗ dghostVar γ.hook (DFrac.own (1 : Qp).half) hk ∗
      ownDBN db γ.db st.nm st.C ∗ A st.tx st.nm st.C st.S ∗ txDB st.tx st.nm db ∗
      sync.ownRWMutex (bF go!"mu" b) (bmGuard γ.db b) ∗ bDB γ db ∗ rtBL γ P b st.nm (st.C, st.R)) ∗
    batchGhost γ P st c ∗ ⌜sessWf P st⌝)

/-- The held lock at a fixed generation map. -/
abbrev batchLockedG (γ : BNames) (P : BParams) (b : Loc) (st : BSess)
    (G : GoString → Nat) (c : Bool := false) : IProp GF :=
  batchLockedWith (writerG G) γ P b st c

theorem batchLocked_gen (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (c : Bool := false) :
    batchLocked (GF := GF) γ P b st c ⊢ ∃ G, batchLockedG γ P b st G c := by
  unfold batchLocked batchLockedAt batchPhys batchLockedG batchLockedWith
  iintro ⟨%t, %db, Ht, Hown,
    ⟨%hk, Htx, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, ⟨%G, HtxG⟩, Hrest⟩, Hg, Hwf⟩
  iexists G, t, db
  iframe Ht Hown Hg Hwf
  iexists hk
  iframe

theorem batchLockedG_forget (γ : BNames) (P : BParams) (b : Loc) (st : BSess)
    (G : GoString → Nat) (c : Bool := false) :
    batchLockedG (GF := GF) γ P b st G c ⊢ batchLocked γ P b st c := by
  unfold batchLockedG batchLockedWith batchLocked batchLockedAt batchPhys
  iintro ⟨%t, %db, Ht, Hown,
    ⟨%hk, Htx, Hpend, Hdel, HW, Hhkf, Hhk, Hdb, HtxG, Hrest⟩, Hg, Hwf⟩
  iexists t, db
  iframe Ht Hown Hg Hwf
  iexists hk
  iframe Htx Hpend Hdel HW Hhkf Hhk Hdb Hrest
  iexists G
  iexact HtxG

variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

abbrev batchTx.UnsafeDelete.specWith (A : Loc → DBNames → Data → Data → IProp GF) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF)
    (Pr : GMap GoString BktData → IProp GF) (b t : Loc) (st : BSess)
    (bk : GoInterface) (bi : BucketInfo) (key : GoSlice) (kb : GoString) (dk : DFrac)
    (own : Bool) (q : Qp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗ btWWith A t st ∗
      isBucket bk bi ∗ (if own then key ↦*{dk} kb else txBytes st.tx st.nm key kb) ∗
      srdPut γ P b bi.name q }}
    (App (App (Val (btOf t @!! go.GoType.PointerType batchTx.ty @!! go!"UnsafeDelete"))
      (Val #bk)) (Val #key))
  {{ RET #(); btWWith A t (st.del bi kb) ∗
      (if own then key ↦*{dk} kb else txBytes st.tx st.nm key kb) ∗ srdPut γ P b bi.name q }}

abbrev batchTx.UnsafeDelete.specG : Prop :=
  ∀ G : GoString → Nat, batchTx.UnsafeDelete.specWith (GF := GF) (hG := hG) (writerG G)

abbrev batchTxBuffered.UnsafeDelete.specCellWith (A : Loc → DBNames → Data → Data → IProp GF)
    (secured : Bool) : Prop :=
  ∀ (γ : BNames) (P : BParams) (W Pk : IProp GF) (Pr : GMap GoString BktData → IProp GF) (b : Loc) (t : Loc) (st : BSess)
    (bk : GoInterface) (bi : BucketInfo) (key : GoSlice) (kb : GoString) (dk : DFrac) (own : Bool) (q : Qp),
  P.has bi → sint.Z st.pend + 1 < 2 ^ 58 → P.hk bi.name kb = false → ¬ fkKey bi.name kb →
  (P.SB bi.name = true → (sData P st.S).lookup (bi.name, kb) ≠ none →
    (vData P (st.C, st.R)).lookup (bi.name, kb) ≠ none) →
  ∀ (c k : Bool) {_hkc : k ≤ c},
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗ isBackend γ P W Pk b Pr ∗
      bF go!"batchTx" b ↦□ t ∗ batchLockedWith A γ P b st c ∗ isBucket bk bi ∗
      (if own then key ↦*{dk} kb else txBytes st.tx st.nm key kb) ∗
      rbPutCell secured γ P bi.name st.S k ∗ dlPut γ P bi.name ∗ srdPut γ P b bi.name q }}
    (App (App (Val (t @!! go.GoType.PointerType batchTxBuffered.ty @!! go!"UnsafeDelete")) (Val #bk)) (Val #key))
  {{ RET #(); batchLockedWith A γ P b (st.del bi kb k) c ∗
      (if own then key ↦*{dk} kb else txBytes st.tx st.nm key kb) ∗ rbPutCell secured γ P bi.name (st.del bi kb k).S k ∗
      dlPut γ P bi.name ∗ srdPut γ P b bi.name q }}

/-- Preserve the same generation map across the buffered delete in either mode. -/
abbrev batchTxBuffered.UnsafeDelete.specCellG (secured : Bool) : Prop :=
  ∀ G : GoString → Nat,
    batchTxBuffered.UnsafeDelete.specCellWith (GF := GF) (hG := hG) (writerG G) secured

end Perennial.EtcdGrove.backend
end
