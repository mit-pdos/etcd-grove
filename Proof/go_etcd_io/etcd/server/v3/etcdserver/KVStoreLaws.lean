/-
**The server's store invariant's laws** (strict M1, 2026-11-05): the draft's `kvAus.law`,
`kvPeek.law`, `histLb_boot.law` and `bootStore.law` (`KVStoreApi.lean`), each the
generic one of `KVStoreCore.lean` at the raft witness `kvNx γr` and the compaction permit
`crevOk γr` (`kvStoreInv_eq`, by `rfl`), over mvcc's API laws as hypotheses (`persistent.law`,
`mvccState_reachable.law`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVStoreApi
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.WinTieApply
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
namespace Perennial
namespace EtcdGrove
namespace srvApi
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc mvcc.api

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- `apply.cmpRevAfter` is the core's `crevAfter`. -/
theorem cmpRevAfter_eq (c : Int) (rev : w64) : apply.cmpRevAfter c rev = crevAfter c rev := rfl

/-- **The builders** (`kvAus.law`). -/
theorem kvAus_holds (Hp : persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF)) :
    kvAus.law (GF := GF) := by
  intro kv γ γr on γs
  rw [kvStoreInv_eq]
  simp only [cmpRevAfter_eq, kvReadAt_eq]
  exact kvAusG (kvNx γr) (crevOk γr) Hp Hr kv γ γs

/-- **The watch path's peek** (`kvPeek.law`). -/
theorem kvPeek_holds (Hp : persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF)) :
    kvPeek.law (GF := GF) := by
  intro kv γ γr on γs E hE
  rw [kvStoreInv_eq]
  simp only [histLb_eq]
  exact kvPeekG (kvNx γr) (crevOk γr) Hp Hr kv γ γs E hE

/-- **The boot's bound** (`histLb_boot.law`). -/
theorem histLb_boot_holds (Hp : persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) : histLb_boot.law (GF := GF) := by
  intro kv γ γr on γs
  rw [kvStoreInv_eq, histLb_eq]
  exact histLb_bootG (kvNx γr) (crevOk γr) Hp Hr kv γ γs

/-- **The boot's store invariant** (`bootStore.law`): the witness of the empty history from the
committed raft log's empty prefix, the permit of `-1`. -/
theorem bootStore_holds (Hp : persistent.law (GF := GF)) : bootStore.law (GF := GF) := by
  intro kv γ γr on γs h0
  haveI := Hp.1 kv γ
  rw [kvStoreInv_eq]
  iintro ⟨#Hm, Hs, Hf, #Hlb⟩
  iunfold newServerStoreFreshA at Hf
  icases Hf with ⟨Hst, Hcr, Hsl, Hnl⟩
  iapply bootStoreG (kvNx γr) (crevOk γr) Hp kv γ γs
  iframe Hm Hs Hst Hcr Hsl Hnl
  isplitl []
  · iunfold kvNx
    iexists []
    iframe Hlb
    ipureintro
    refine ⟨h0, fun cs hcs k v l hk => ?_, fun cs hcs => ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
      rcases hcs with rfl | rfl <;> simp at hk
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
      rcases hcs with rfl | rfl <;> simp
  iunfold crevOk
  iapply kvCpAt_of_log γr [] (-1) (fun _ => Int.le_refl _) $$ [Hlb]
  iframe Hlb
  iunfold kvCpOk
  ileft; ipureintro; rfl

/-- The mode-off raft witness is `KVApply`'s `kvNxOff` (by `rfl`). -/
theorem kvNx_off (γr : ReadNames) : kvNx (GF := GF) γr = kvNxOff γr.raft γr.kv := rfl

/-- **The server's witness and permit are persistent and timeless** (`envWitOk`, which the
apply thread's `srvKVInvsOff` carries). -/
theorem envWitOk_srv (E : apply.AEnv GF) (γr : ReadNames) (on : Bool)
    (hNx : E.Nx = kvNx γr) (hCp : E.Cp = crevOk γr) : envWitOk E := by
  unfold envWitOk; rw [hNx, hCp]
  exact ⟨fun _ => inferInstance, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance⟩

/-- **The draft's `srvKVInvsA` from the apply thread's `srvKVInvsOff`** and the ties of the store
handle, the witness and the permit (strict M1, 2026-11-05: `srvKVInvsOff`, below the KV model, has
no tie naming it; the server's mode-level facts carry them). -/
theorem srvKVInvsA_of (on : Bool) (E : apply.AEnv GF) (γr : ReadNames) (wsl : Loc)
    (h : E.kv = wsIfaceA wsl ∧ E.Nx = kvNx γr ∧ E.Cp = crevOk γr) :
    srvKVInvsOff (GF := GF) E γr ⊢ srvKVInvsA on E γr wsl := by
  iintro H
  iunfold srvKVInvsOff at H
  icases H with ⟨#Hk, -, #Hr, #Hs, %Hm, -⟩
  iunfold srvKVInvsA
  iframe Hk Hr
  isplitl
  · rw [kvStoreInv_eq, ← h.2.1, ← h.2.2]; iexact Hs
  · ipureintro; exact ⟨h.1, h.2.1, h.2.2, Hm.1⟩

/-- **The apply thread's `srvKVInvsOff` from the store invariant**, the KV and raft invariants and the
KV certificates' (`kvCertInvOff`, the server's own), at the server's witness and permit (the mode
off: `srvKVInvsOff` ties `E.Nx` to `kvNxOff`, 2026-11-06), and the lessor-window tie (F4). -/
theorem srvKVInvs_of (Hp : persistent.law (GF := GF)) (E : apply.AEnv GF)
    (γr : ReadNames) (hNx : E.Nx = kvNx γr) (hCp : E.Cp = crevOk γr)
    (hm : γr.kv.cret = E.cret) (hlm : γr.kv.lm = E.lm) :
    kvInvOff (GF := GF) γr.raft γr.kv ∗ kvCertInvOff γr.raft γr.kv ∗ srvRaftLogInv γr.raft ∗
      kvStoreInv E.kv E.γ γr false E.γs ∗ winTieRes E (clusterNoSnap γr.raft.raft.cl → E.lg = false) ⊢ srvKVInvsOff E γr := by
  haveI : Persistent (kvStoreInv (GF := GF) E.kv E.γ γr false E.γs) := by
    rw [kvStoreInv_eq]; exact kvStoreInvG_persistent Hp E.kv E.γ (kvNx γr) (crevOk γr) E.γs
  iintro ⟨#Hk, #Hc, #Hr, #Hs, #Ht⟩
  iunfold srvKVInvsOff
  iframe Hk Hc Hr
  isplitl
  · rw [hNx, hCp, ← kvStoreInv_eq]; iexact Hs
  isplitl
  · ipureintro; exact ⟨hm, envWitOk_srv E γr false hNx hCp, hCp⟩
  isplitl
  · ipureintro; exact hNx
  isplitl
  · ipureintro; exact hlm
  iexact Ht

end laws

/-! ## The sender's image (§3b-§3c) -/

section snap
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- MVCC returns the same backend resource after snapshot.
The live caller pairs its fractional share with the timer observation. -/
abbrev snapshotWith (kv : GoInterface) (γ : MvccName) (bk : mvcc.KBReal) (Pk B : IProp GF) : Prop :=
  ∀ (qo : Qp) (R : IProp GF)
    (Q : GMap (GoString × GoString) GoString → GMap GoString backend.BktData → Prop)
    (Φ : MvccState → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isMvcc kv γ ∗ B ∗ backend.bOpen bk.γB qo ∗ backend.wbTok bk.γB ∗
      threadTok ∗ backend.rdTok bk.γB bk.P bk.be ∗ R ∗
      □ (∀ (d : GMap (GoString × GoString) GoString) (r : GMap GoString backend.BktData),
        R -∗ Pk -∗ backend.hkOwn bk.γB d -∗ backend.rbOwn bk.γB r -∗ ⌜Q d r⌝) ∗
      AU <{ ∃∃ (σ : MvccState), mvccState γ σ ∗ ⌜σ.pending = none⌝ }>
        @ ⊤ \ ↑mvccN, ∅ <{ mvccState γ σ, COMM Φ σ }> }}
    (App (Val (bk.be @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty
      @!! go!"Snapshot")) (Val #()))
  {{ (sp : Loc) (D : backend.Data),
      RET #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.snapshot.ty) #sp);
      backend.snapOpen sp D ∗ backend.bOpen bk.γB qo ∗ backend.rdTok bk.γB bk.P bk.be ∗ R ∗
      B ∗ ⌜Q (backend.hkData bk.P D) (backend.rbData bk.P D)⌝ ∗
      (backend.hvV bk.γB true -∗ ⌜backend.hvWfD bk.P D⌝) ∗
      ∃ (σ : MvccState) (u : Bool), Φ σ ∗ mvccImage D σ.log σ.crev u }}

theorem snapImageWith (Hp : persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (B : IProp GF)
    (Nx : mvcc.Log → IProp GF) (Cp : Int → IProp GF)
    [∀ l, Persistent (Nx l)] [∀ l, Timeless (Nx l)] [∀ c, Persistent (Cp c)]
    [∀ c, Timeless (Cp c)] [ThreadBoundLe GF (2 ^ 29)] (kv : GoInterface) (γ : MvccName)
    (γs : KVSNames) {q : Qp} (log : mvcc.Log) (c : Int) (bk : mvcc.KBReal) (Pk : IProp GF)
    (hImg : snapshotWith kv γ bk Pk B)
    (qo : Qp)
    (R : IProp GF)
    (Q : GMap (GoString × GoString) GoString → GMap GoString backend.BktData → Prop) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      kvStoreInvG kv γ Nx Cp γs ∗ wStQ γs q log c ∗ B ∗
      backend.bOpen bk.γB qo ∗ backend.wbTok bk.γB ∗ threadTok ∗ backend.rdTok bk.γB bk.P bk.be ∗ R ∗
      □ (∀ (d : GMap (GoString × GoString) GoString) (r : GMap GoString backend.BktData),
        R -∗ Pk -∗ backend.hkOwn bk.γB d -∗ backend.rbOwn bk.γB r -∗ ⌜Q d r⌝) }}
    (App (Val (bk.be @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty
      @!! go!"Snapshot")) (Val #()))
  {{ (sp : Loc) (D : backend.Data),
      RET #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.snapshot.ty) #sp);
      backend.snapOpen sp D ∗ backend.bOpen bk.γB qo ∗ backend.rdTok bk.γB bk.P bk.be ∗ R ∗
      B ∗ wStQ γs q log c ∗ ⌜Q (backend.hkData bk.P D) (backend.rbData bk.P D)⌝ ∗
      (backend.hvV bk.γB true -∗ ⌜backend.hvWfD bk.P D⌝) ∗
      ⌜imageStOk log c⌝ ∗ ∃ u : Bool, mvccImage D log c u }} := by
  haveI := kvStoreInvG_persistent Hp kv γ Nx Cp γs
  iintro %Ψ ⟨#Hpkg, #Hk, Hw, HB, Ho, Hwb, Htok, Hrd, HR, #HQ⟩ HΨ
  -- the writer's state reachable (the image certificate carries it to the receiver's `Restore`)
  imod writer_facts Nx Cp Hp Hr kv γ γs log c $$ Hk Hw with ⟨Hw, -, -, -, %Hre⟩
  ihave HAU := au_snap Nx Cp Hp kv γ γs log c (wStQ γs q log c) $$ Hk Hw []
  · iintro H; iexact H
  ihave #Hk' := Hk
  iunfold kvStoreInvG at Hk'
  icases Hk' with ⟨#Hm, -⟩
  iunfold auSnap at HAU
  iapply (hImg qo R Q (fun σ => iprop(⌜σ = stAt log c⌝ ∗ wStQ γs q log c)))
    $$ [HB Ho Hwb Htok Hrd HR HAU]
  · iframe #; iframe
  iintro !> %sp %D ⟨Hsn, Ho, Hrd, HR, HB, %HQD, Hwf, %σ, %u, ⟨%Hσ, Hw⟩, #Him⟩
  subst Hσ
  iapply HΨ
  iframe Hsn Ho Hrd HR HB Hw Hwf
  isplitr
  · ipureintro; exact HQD
  isplitr
  · ipureintro; exact Hre
  iexists u
  rw [show (stAt log c).log = log from rfl, show (stAt log c).crev = c from rfl]
  iexact Him

/-- **The snapshot at the writer's state, generic** (§3b's composition): `mvccImage_snapshot.law`
at the update `kvAus`' snapshot builder makes from the store invariant (`au_snap`) and the writer's
half `wSt γs log c` (given back): the snapshot's data `D` is the image of `(log, c)`, the client's
observation `Q` holds. What `senderImage.law` (the mode off, at the model's state) and the merged
snapshot's window (`SnapSendBranch.mergedCreate_window`, either auth mode) use. -/
theorem snapImageG (Hp : persistent.law (GF := GF)) (Hr : mvccState_reachable.law (GF := GF))
    (hImg : mvccImage_snapshot.law (GF := GF) (hG := hG))
    (hSnap : backend.backend.Snapshot.spec (GF := GF) (hG := hG))
    (Nx : mvcc.Log → IProp GF) (Cp : Int → IProp GF)
    [∀ l, Persistent (Nx l)] [∀ l, Timeless (Nx l)] [∀ c, Persistent (Cp c)]
    [∀ c, Timeless (Cp c)] [ThreadBoundLe GF (2 ^ 29)] (kv : GoInterface) (γ : MvccName)
    (γs : KVSNames) {q : Qp} (log : mvcc.Log) (c : Int) (bk : mvcc.KBReal) (Pk : IProp GF) (qo : Qp)
    (R : IProp GF)
    (Q : GMap (GoString × GoString) GoString → GMap GoString backend.BktData → Prop) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      kvStoreInvG kv γ Nx Cp γs ∗ wStQ γs q log c ∗ mvccBackend γ 1 (etcdStorage bk) Pk ∗
      backend.bOpen bk.γB qo ∗ backend.wbTok bk.γB ∗ threadTok ∗ backend.rdTok bk.γB bk.P bk.be ∗ R ∗
      □ (∀ (d : GMap (GoString × GoString) GoString) (r : GMap GoString backend.BktData),
        R -∗ Pk -∗ backend.hkOwn bk.γB d -∗ backend.rbOwn bk.γB r -∗ ⌜Q d r⌝) }}
    (App (Val (bk.be @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty
      @!! go!"Snapshot")) (Val #()))
  {{ (sp : Loc) (D : backend.Data),
      RET #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.snapshot.ty) #sp);
      backend.snapOpen sp D ∗ backend.bOpen bk.γB qo ∗ backend.rdTok bk.γB bk.P bk.be ∗ R ∗
      mvccBackend γ 1 (etcdStorage bk) Pk ∗ wStQ γs q log c ∗ ⌜Q (backend.hkData bk.P D) (backend.rbData bk.P D)⌝ ∗
      (backend.hvV bk.γB true -∗ ⌜backend.hvWfD bk.P D⌝) ∗
      ⌜imageStOk log c⌝ ∗ ∃ u : Bool, mvccImage D log c u }} := by
  exact snapImageWith Hp Hr (mvccBackend γ 1 (etcdStorage bk) Pk) Nx Cp kv γ γs log c bk Pk
    (hImg hSnap kv γ bk Pk) qo R Q

/-- **The merged snapshot's send** (`senderImage.law`, proved): `snapImageG` at the model's state
`(kvModel A, crevOf A)`, the image certificate `dbImageA` from the client's observation
(`dbImageA_of_send`). -/
theorem senderImage_holds (Hp : persistent.law (GF := GF))
    (Hr : mvccState_reachable.law (GF := GF)) : senderImage.law (GF := GF) := by
  intro hSnap hImg _ _ kv γ γr γs i A B Pk qo R Q hQ hi
  rw [kvStoreInv_eq]
  haveI := kvStoreInvG_persistent Hp kv γ (kvNx γr) (crevOk γr) γs
  iintro %Ψ ⟨#Hpkg, #Hk, Hw, #Hlb, HB, #Hbit, Ho, Hwb, Htok, Hrd, HR, #HQ⟩ HΨ
  iapply (snapImageG Hp Hr hImg hSnap (kvNx γr) (crevOk γr) kv γ γs (kvModel γr.kv A)
    (crevOf γr.kv A) B Pk qo R Q) $$ [Hw HB Ho Hwb Htok Hrd HR]
  · iframe #; iframe
  iintro !> %sp %D ⟨Hsn, Ho, Hrd, HR, HB, Hw, %HQD, Hwf, %Hre, %u, #Him⟩
  ihave %Hsv := Hwf $$ Hbit
  iapply HΨ
  iframe Hsn Ho Hrd HR HB Hw
  iapply (dbImageA_of_send γr.raft γr.kv i D A u hi (hQ D HQD).1 Hre
    ⟨(hQ D HQD).2, svKeyOk_of_hvWfD B Hsv⟩)
  iframe Hlb Him

/-! ## The Restore builder (§3d) -/

/-- **The Restore contract's precondition from a restore update** (auth-lease S4 item 7b F4, 2026-11-17: the proof of
`restoreArgs_holds` generalized over the update `Q`, so that the server's snapshot path builds it from its tie's
builder `au_restore_tie`): the store's handle from the store invariant, the commit request `True ⇒ True`. -/
theorem restorePreA_of_au (Hp : persistent.law (GF := GF)) (kv : GoInterface) (γ : MvccName)
    (Nx : mvcc.Log → IProp GF) (Cp : Int → IProp GF) (γs : KVSNames) (B B' : mvcc.KBReal) (Pk Pk' : IProp GF)
    (σ' : MvccState) (u : Bool) (Ls : List w64) (dq : DFrac) (f : GoFunc) (Pre Q' Post : IProp GF)
    (Q : MvccState → IProp GF) (hre : MvccReachable σ') (hpe : σ'.pending = none)
    (hit : ∀ it lid, (mvcc.pendItems σ'.log []).lookup it = some lid →
      lid ∈ Ls ∧ (it.Key'.length : Int) < 2 ^ 63 - 1) :
    kvStoreInvG (GF := GF) kv γ Nx Cp γs ∗ mvccOpen γ ∗ mvccBackend γ 1 B Pk ∗
      mvccStorageFor B' Pk' σ'.log σ'.crev u ∗ backend.plHookAt B'.γB dq f ∗ Pre ∗
      mvcc.api.hookRun Pk' f Pre Q' ∗ (Q' ={⊤}=∗ Pk' ∗ Post) ∗ lease.leaseOwn (mvccLeases γ) Ls ∅ ∗
      auRestore γ σ' Q ⊢
    restorePreA kv γ B B' Pk Pk' σ' u Ls dq f Pre Q' Post iprop(True) iprop(True) Q := by
  haveI := Hp.1 kv γ
  iintro ⟨Hk, Ho, HB, HB', Hh, HPre, Hrun, HQ', Hl, HAU⟩
  iunfold kvStoreInvG at Hk
  icases Hk with ⟨#Hm, -⟩
  iunfold restorePreA
  iframe Hm Ho HB HB' Hh HPre Hrun HQ' Hl HAU
  isplitr
  · ipureintro; exact ⟨hre, hpe⟩
  isplitr
  · ileft; iintro !> -; itrivial
  ipureintro; exact hit

/-- **The Restore builder, proved** (`restoreArgs.law`): `au_restore` at the raft witness
`kvNx γr` of the snapshot's log `A'` and the permit `crevOk γr` of its compaction revision, the
restored state extending the apply thread's (`kvModel_prefix`, `crevOf_mono`); the store's handle
from the store invariant, the commit request `True ⇒ True` (`backend.commitReq_true`). -/
theorem restoreArgs_holds (Hp : persistent.law (GF := GF)) : restoreArgs.law (GF := GF) := by
  intro kv γ γr on γs log c A A' B B' Pk Pk' u Ls dq f Pre Q' Post
  dsimp only
  intro hlog hc hAA hre hkey hit
  rw [kvStoreInv_eq]
  haveI := kvStoreInvG_persistent Hp kv γ (kvNx γr) (crevOk γr) γs
  simp only [stAt_log, stAt_crev] at hit ⊢
  iintro ⟨#Hk, Hw, Hc, #Hlb, #Hcp, Ho, HB, HB', Hh, HPre, Hrun, HQ', Hl⟩
  have hl : log <+: kvModel γr.kv A' := by
    rw [hlog]; exact kvModel_prefix γr.kv A A' hAA
  have hcc : c ≤ crevOf γr.kv A' := by
    rw [hc]; exact crevOf_mono γr.kv A A' hAA
  ihave #Hnx : kvNx (GF := GF) γr (kvModel γr.kv A') $$ []
  · iunfold kvNx; iexists A'; iframe Hlb; ipureintro; exact ⟨rfl, hkey⟩
  ihave HAU := au_restore (kvNx γr) (crevOk γr) Hp kv γ γs log (kvModel γr.kv A') c
    (crevOf γr.kv A') hl hcc $$ Hk Hw Hc Hnx Hcp
  iapply (restorePreA_of_au Hp kv γ (kvNx γr) (crevOk γr) γs B B' Pk Pk'
    (stAt (kvModel γr.kv A') (crevOf γr.kv A')) u Ls dq f Pre Q' Post _ hre rfl
    (by simp only [stAt_log]; exact hit))
  simp only [stAt_log, stAt_crev]
  iframe Hk Ho HB HB' Hh HPre Hrun HQ' Hl HAU

end snap

end srvApi
end EtcdGrove
end Perennial
