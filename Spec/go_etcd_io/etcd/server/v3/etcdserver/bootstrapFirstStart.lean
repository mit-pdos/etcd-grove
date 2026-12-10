/- Lean-first (no Rocq counterpart).

# The first start's specs of `bootstrap`'s callees, apart (i85 route A, A1 part 2, 2026-12-10)

`bootstrap`'s first start uses only the first-start arms of `bootstrapBackend.spec` and
`bootstrappedCluster.Finalize.spec` (`bootstrapBackend.spec_fresh`, `bootstrappedCluster.Finalize.spec_fresh`). Their
proofs' restart arms take hypotheses a first start never needs (`recoverSnapshot`'s, through `ConfState.String`;
`RaftCluster.Recover.specFolded`; ...). So that a first-start result takes none of them, this file states:

* `bootstrapBackend.specFirstGen`, `bootstrappedCluster.Finalize.specFirstGen`: the specs' first-start arms (Go's
  `haveWAL = false`), every parameter as in the spec, the `match`/`if` on the case reduced. `X.specFirstGen_of_spec`:
  each is a case of `X.spec`.
* `bootstrapBackend.specFirst`, `bootstrappedCluster.Finalize.specFirst`: the conclusions of `X.spec_fresh`, word for
  word (`X.specFirst_of_spec` is `X.spec_fresh`: weakenings of `X.spec`), and `X.specFirst_of_gen`, `spec_fresh`'s
  proof over the arm alone.
* `bootstrap.specFirst`: `bootstrap.spec` itself, the name `bootstrap.wp_proofFirst` (over the two specs above in
  place of the full ones) proves it under.

No axiom states any of them: they are the statements of theorems (`Proof/.../bootstrapBackend.lean`,
`bootstrappedCluster__Finalize.lean`, `bootstrap.lean`), not trusted text.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrappedCluster__Finalize
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrap

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapBackend.spec`'s first-start arm** (`haveWAL = false`, `rp = none`), the `match` reduced, `Exist`'s
premise unconditional. -/
abbrev bootstrapBackend.specFirstGen : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (Fx : IProp GF) (mf : BModeF HasLC.hasLC GF) (D0 : backend.Data)
    (Qc0 Qo0 : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF) (xb : Prop),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗ Fx }}
    (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
    {{ (b : Bool), RET #b; Fx ∗ ⌜(b = false → D0 = ∅) ∧ (b = true → xb)⌝ }} →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗
      srvTermPos cl ∗
      iprop(⌜bkImage.bkPreImage D0⌝ ∗ Fx ∗
          (Fx -∗ ∀ (P : backend.BParams) (W Pk : backend.BNames → IProp GF),
            backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' D0 Qc0 Qo0 P W Pk mf) ∗
          □ (∀ i0 : Fs.Ino, bootIcLaw cl (bootP (storage.openLimit cfg)) (mf.at i0))) ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      iprop(
        ⌜err ≠ GoInterface.nil ∧ xb⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗
        ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data) (i0 : Fs.Ino),
          bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D ∧ (bk.beExist' = false → D0 = ∅)⌝ ∗
          bootBackendRows cfg bk γA cil d cl (Lk := Lk)
            (Hp := storage.openOutM (config.backendPathOf cfg.DataDir') d.γB d.P (fun _ => mvcc.api.mvccW d.gx)
              (fun γB => batchLockInv γA (metaTMR cl γA.ph γB d.P (Ir γB))) cfg.UnsafeNoFsync' Qo0 i0 mf) ∗
          bootBackendNewM cl N γA d D (mf.at i0).tagOf (Ir := Ir) ∗ backend.wbTok d.γB) }}

/-- `bootstrapBackend.specFirstGen` is a case of `bootstrapBackend.spec`. -/
theorem bootstrapBackend.specFirstGen_of_spec (h : bootstrapBackend.spec (GF := GF) (hG := hG)) :
    bootstrapBackend.specFirstGen (GF := GF) (hG := hG) := by
  intro _ _ cfg N cl Lk Ir Fx mf D0 Qc0 Qo0 xb h1 h2 h3 h4 hEx
  exact h cfg false none N cl Lk Ir Fx mf D0 Qc0 Qo0 xb h1 h2 h3 h4 (fun _ => hEx)

/-- **`bootstrapBackend`'s first start, as `bootstrap` uses it**: `bootstrapBackend.spec_fresh`'s conclusion, word
for word. -/
abbrev bootstrapBackend.specFirst : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (N : Nat) (cl : Cluster)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF),
  cfg.DataDir'.length < 2 ^ 60 →
  bootCfgOk cfg → N + 7 + bootWB ≤ backend.wbInit → storage.dbOpensOk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ srvTermPos cl ∗ backend.fileFree (config.backendPathOf cfg.DataDir') ∗
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (App (Val (@! bootstrapBackend)) (Val #cfg)) (Val #false))
  {{ (bkl : Loc) (err : GoInterface), RET (PairV #bkl #err);
      ⌜err = GoInterface.nil⌝ ∗
      ∃ (bk : bootstrappedBackend) (γA : ApplyNames) (cil : Loc) (d : mvcc.KBReal) (D : backend.Data),
        bkl ↦ bk ∗ ⌜bk.snapshot' = null ∧ bootBackendData γA d D⌝ ∗
        bootBackendRows cfg bk γA cil d cl (Lk := Lk) ∗ bootBackendNew cl N γA d D (Ir := Ir) ∗
        backend.wbTok d.γB }}

/-- `bootstrapBackend.specFirst` is `bootstrapBackend.spec_fresh`'s conclusion: a weakening of `bootstrapBackend.spec`
(given `bootstrapBackend.existFree.law`). -/
theorem bootstrapBackend.specFirst_of_spec (h : bootstrapBackend.spec (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG)) :
    bootstrapBackend.specFirst (GF := GF) (hG := hG) :=
  bootstrapBackend.spec_fresh h hExF

open Iris.ProofMode in
/-- `bootstrapBackend.spec_fresh`'s proof over the first-start arm alone. -/
theorem bootstrapBackend.specFirst_of_gen (h : bootstrapBackend.specFirstGen (GF := GF) (hG := hG))
    (hExF : bootstrapBackend.existFree.law (GF := GF) (hG := hG)) :
    bootstrapBackend.specFirst (GF := GF) (hG := hG) := by
  intro _ _ cfg N cl Lk Ir h1 h2 h3 h4
  have hEx : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.fileutil ∗
      backend.fileFree (config.backendPathOf cfg.DataDir') }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.fileutil.Exist)) (Val #(config.backendPathOf cfg.DataDir')))
      {{ (b : Bool), RET #b; backend.fileFree (config.backendPathOf cfg.DataDir') ∗
        ⌜(b = false → (∅ : backend.Data) = ∅) ∧ (b = true → False)⌝ }} := by
    iintro %Φ Hpre HΦ
    wp_apply (hExF (config.backendPathOf cfg.DataDir')) $$ [Hpre] as Hf
    · iexact Hpre
    iapply HΦ
    iframe Hf
    ipureintro
    exact ⟨fun _ => rfl, fun h => nomatch h⟩
  iintro %Φ ⟨#Hpkg, #Hzlg, Hfg, #Hvoff, #Htp, Hfree, HLB, HIr⟩ HΦ
  wp_apply (h cfg N cl Lk Ir (backend.fileFree (config.backendPathOf cfg.DataDir')) .plain ∅
      (fun _ => iprop(True)) (fun _ => iprop(True)) False h1 h2 h3 h4 hEx)
    $$ [Hfg Hfree HLB HIr] as %bkl %err Hr
  · try dsimp only
    iframe Hfg Hfree HLB HIr
    try iframe #
    isplitr
    · ipureintro; exact Or.inl rfl
    isplitr
    · iintro Hf %P %W %Pk
      simp only [newFileM]
      iapply backend.fileHolds_L
      iapply fileHolds_of_fileFree $$ Hf
    iintro !> %_
    iunfold bootIcLaw
    iintro !> %_ %_ %_ %_ %_
    simp only [BModeF.at, kbIcM]
    itrivial
  iapply HΦ
  icases Hr with (%hx | ⟨%Herr, %bk, %γA, %cil, %d, %D, %i0, Hbk, %hpure, Hrows, Hnew, Hwb⟩)
  · first | exact hx.elim | exact hx.2.elim
  isplitr
  · ipureintro; exact Herr
  iexists bk, γA, cil, d, D
  iframe Hbk Hwb
  isplitr
  · ipureintro; exact ⟨hpure.1, hpure.2.1⟩
  isplitl [Hrows]
  · iapply bootBackendRows_mono
    iframe Hrows
    simp only [storage.openOutM]
    iintro ⟨Hp, -⟩
    iexact Hp
  rw [bootBackendNew_M]
  iExactEq Hnew
  simp [BModeF.at, BMode.tagOf]

/-- **`bootstrappedCluster.Finalize.spec`'s first-start arm** (`!s.wal.haveWAL`), at every mode tag `tg`, the `if`s
reduced; the restart's parameters (`id`, `cid`, `mem'`) and premise dropped. -/
abbrev bootstrappedCluster.Finalize.specFirstGen : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (c s : Loc)
    (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (bw : bootstrappedWAL) (d : mvcc.KBReal) (W Pk : backend.BNames → IProp GF) (N : Nat)
    (D : backend.Data) (dq dqs dqb dqw : DFrac) (tg : Option Fs.Ino),
  bootGo.membersOk cfg U →
  bootGo.initMapOk U cfg.InitialClusterToken' →
  bc.nodeID' = bootGo.id cfg U → bw.haveWAL' = false →
  bk.be' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be →
  d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI → d.P.has mvcc.clusterBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗
      sto.wal' ↦{dqw} bw ∗ clusterBuilt bc.cl' U cfg ∗
      backend.newPostKM d.γB d.P W Pk (bootLeft N) d.be D tg ∗ backend.wbTok d.γB }}
    (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize"))
      (Val #cfg)) (Val #s))
  {{ (err : GoInterface), RET #err;
      c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗ sto.wal' ↦{dqw} bw ∗
      bootNewPostIn d.γB d.P W Pk (bootLeft N) d.be (bootGo.withMemBkts D) tg ∗
      backend.rbClaimToks d.γB d.P membership.memberBkts ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootClusterDone U cfg bc.cl' d.be) }}

/-- `bootstrappedCluster.Finalize.specFirstGen` is a case of `bootstrappedCluster.Finalize.spec`. -/
theorem bootstrappedCluster.Finalize.specFirstGen_of_spec
    (h : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG)) :
    bootstrappedCluster.Finalize.specFirstGen (GF := GF) (hG := hG) := by
  intro cfg U c s bc sto bk bw d W Pk N D dq dqs dqb dqw tg Hok HiOk Hid Hhw Hbe Hm Hmr Hcl
  have h' := h cfg U c s bc sto bk bw d W Pk N D dq dqs dqb dqw (W64 0) (W64 0) ∅ tg
    (fun _ => ⟨Hok, HiOk, Hid⟩) (fun ht => absurd (Hhw.symm.trans ht) Bool.false_ne_true) Hbe Hm Hmr Hcl
  simp only [Hhw, Bool.false_eq_true, ↓reduceIte] at h'
  exact h'

/-- **`Finalize`'s first start, as `bootstrap` uses it**: `bootstrappedCluster.Finalize.spec_fresh`'s conclusion,
word for word. -/
abbrev bootstrappedCluster.Finalize.specFirst : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (c s : Loc)
    (bc : bootstrappedCluster) (sto : bootstrappedStorage) (bk : bootstrappedBackend)
    (bw : bootstrappedWAL) (d : mvcc.KBReal) (W Pk : backend.BNames → IProp GF) (N : Nat)
    (D : backend.Data) (dq dqs dqb dqw : DFrac),
  bootGo.membersOk cfg U →
  bootGo.initMapOk U cfg.InitialClusterToken' →
  bc.nodeID' = bootGo.id cfg U → bw.haveWAL' = false →
  bk.be' = interface.mkOk
    (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #d.be →
  d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI → d.P.has mvcc.clusterBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗
      sto.wal' ↦{dqw} bw ∗ clusterBuilt bc.cl' U cfg ∗
      backend.newPostK d.γB d.P W Pk (bootLeft N) d.be D ∗ backend.wbTok d.γB }}
    (App (App (Val (c @!! go.GoType.PointerType bootstrappedCluster.ty @!! go!"Finalize"))
      (Val #cfg)) (Val #s))
  {{ (err : GoInterface), RET #err;
      c ↦{dq} bc ∗ s ↦{dqs} sto ∗ sto.backend' ↦{dqb} bk ∗ sto.wal' ↦{dqw} bw ∗
      backend.newPostK d.γB d.P W Pk (bootLeft N) d.be (bootGo.withMemBkts D) ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗ bootClusterDone U cfg bc.cl' d.be) }}

/-- `bootstrappedCluster.Finalize.specFirst` is `bootstrappedCluster.Finalize.spec_fresh`'s conclusion: a weakening
of `bootstrappedCluster.Finalize.spec`. -/
theorem bootstrappedCluster.Finalize.specFirst_of_spec
    (h : bootstrappedCluster.Finalize.spec (GF := GF) (hG := hG)) :
    bootstrappedCluster.Finalize.specFirst (GF := GF) (hG := hG) :=
  bootstrappedCluster.Finalize.spec_fresh h

open Iris.ProofMode in
/-- `bootstrappedCluster.Finalize.spec_fresh`'s proof over the first-start arm alone. -/
theorem bootstrappedCluster.Finalize.specFirst_of_gen
    (h : bootstrappedCluster.Finalize.specFirstGen (GF := GF) (hG := hG)) :
    bootstrappedCluster.Finalize.specFirst (GF := GF) (hG := hG) := by
  intro cfg U c s bc sto bk bw d W Pk N D dq dqs dqb dqw Hok HiOk Hid Hhw Hbe Hm Hmr Hcl
  have h' := h cfg U c s bc sto bk bw d W Pk N D dq dqs dqb dqw none Hok HiOk Hid Hhw Hbe Hm Hmr Hcl
  simp only [backend.newPostK_eq]
  iintro %Φ Hpre HΦ
  iapply h' $$ Hpre
  iintro !> %err ⟨Hc, Hs, Hbk, Hbw, Hnew, HtM, Hr⟩
  iapply HΦ
  ihave Hnew := bootNewPostIn_newPostK _ _ _ _ _ _ _ _ $$ [Hnew HtM]
  · iframe Hnew HtM
  iframe

end spec

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **`bootstrap`'s first start over the first-start specs of its callees**: `bootstrap.spec` itself, under the name
`bootstrap.wp_proofFirst` proves it (taking `bootstrapBackend.specFirst` and `bootstrappedCluster.Finalize.specFirst`
in place of the full specs, whose proofs take the restart's hypotheses). -/
abbrev bootstrap.specFirst : Prop := bootstrap.spec (GF := GF) (hG := hG)

end spec

end EtcdGrove
end Perennial
