/- Lean-first (no Rocq counterpart).

**`bootstrapStorage`'s first start over the unborn WAL store** (M1 G1, the walk's WAL creation; etcd-grove-d4 hSC,
2026-12-11). `bootstrapStorage(cfg, be, nil, cl)` (`bootstrap.go:231-240`, fork `ffcd2bf6`) calls
`bootstrapNewWAL(cfg, cl)` (`:892-916`), whose `wal.Create(cfg.Logger, cfg.WALDir(), metadata)` is the skeleton's
`walU.Create.spec` composed with the member invariant's update (`walCreate_member`, `BootFreshWalk.lean`): the
member invariant moves to arm `R` (I-W, I-F, I-S: the store's mark and the code's quarter deposited, `IF_createMOk`),
the code gets the WAL's handle `walHandleU γw h`, `walAbsU γw ½ (made md [] 0)` and the receipt of `Create`'s index-0
snapshot record (`wal.go:181`). `cfg.UnsafeNoFsync` is off (`bootCfgOk`), so `SetUnsafeNoFsync` does not run.

The proofs are `bootstrapNewWAL.wp_proof`'s and `bootstrapStorage.wp_proof`'s (the plain first start's), with
`wal.Create.specSrv` over the WAL area replaced by the unborn store's spec.

Defs tier: lemmas over the callees' specs, taken as hypotheses. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.BootFreshWalk
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.BootFreshRows
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapNewWAL
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapStorage
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.marshalWALMetadata
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__IDFrac
public import Spec.go_etcd_io.etcd.server.v3.config.ServerConfig__WALDir
public import Spec.go_uber_org.zap.Logger__Panic
public import Spec.go_uber_org.zap.Error

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section walk
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapNewWAL(cfg, cl)` over the unborn WAL store** (I-W, I-F, I-S; `bootstrap.go:892-916`): the metadata
(`marshalWALMetadata`: `walMetaEnc nodeID cid`), `wal.Create` in the configuration's WAL directory at the member
(`walCreate_member`), no `SetUnsafeNoFsync` (`cfg.UnsafeNoFsync` false), the record. -/
theorem bootstrapNewWAL.wp_freshU
    (hMeta : marshalWALMetadata.spec (GF := GF) (hG := hG))
    (hID : membership.RaftCluster.ID.specFrac (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (K : SkelK GF) (RH : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName)
    (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hS : walU.Create.spec W cfg) (hmk : IF_createMOk.law K) (hM : (↑memberUN : CoPset) ⊆ W.M)
    (c : Loc) (bc : bootstrappedCluster) (dq dqc : DFrac)
    (cid : w64) (d0 : DA) (hdb : d0.db ≠ .none) (Hnf : cfg.UnsafeNoFsync' = false)
    (Hwne : cfg.DedicatedWALDir' ≠ []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        c ↦{dq} bc ∗ membership.rcCidAddr bc.cl' ↦{dqc} cid ∗ W.isWalStoreU γw ∗
        memberInvU K RH (W.walHandedU γw) cl id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
      (App (App (Val (@! bootstrapNewWAL)) (Val #cfg)) (Val #c))
    {{ (w : Loc), RET #w;
        ∃ (bw : bootstrappedWAL) (h : Loc), w ↦ bw ∗ ⌜bootWalRecF cfg bw h⌝ ∗ W.walHandleU γw h ∗
          walAbsU γw (1 : Qp).half (.made (walMetaEnc bc.nodeID' cid) [] 0) ∗ snapAvailR γa 0 ∗
          c ↦{dq} bc ∗ membership.rcCidAddr bc.cl' ↦{dqc} cid }} := by
  wp_start as ⟨#Hzlg, Hc, Hcid, Hs, #Hmi, Hb⟩
  ihave #Hmpkg : isPkgInit (PROP := IProp GF)
      pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership $$ []
  · iPkgInit
  ihave #Hcpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Hwpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  icases typedPointsto_not_null_dup _ _ _ $$ Hc with ⟨Hc, %Hcnn⟩
  iStructNamedPrefix Hc "C"
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  try wp_auto
  wp_apply (hID bc.cl' dqc cid) $$ [Hcid] as Hcid
  · iframe Hcid
  try wp_auto
  wp_apply (hMeta bc.nodeID' cid) as %md ⟨Hmd, -⟩
  try wp_auto
  imod ownSlice_persist md _ _ $$ Hmd with #Hmd
  wp_apply (hWALDir cfg_ptr DFrac.discard cfg.DedicatedWALDir' Hwne) as -
  · iframe DedicatedWALDirF; try iframe #
  wp_apply (walCreate_member (K := K) (RH := RH) (cl := cl) (id := id) (γw := γw) (γd := γd) (γc := γc) (γt := γt)
      (γa := γa) W cfg hS hmk hM cfg.Logger' md bc.nodeID' cid d0 hdb) $$ [Hs Hb]
    as %w %err Hcr
  · iframe Hs Hb; try iframe #
  icases Hcr with (⟨%Herr, Hh, Hw, H0⟩ | ⟨%Hne, -⟩ | %Hne)
  rotate_left
  · -- FINDING (batch 3): `Create`'s error reaches `cfg.Logger.Panic("failed to create WAL")` (`bootstrap.go:717-720`)
    sorry
  · sorry
  subst Herr
  try wp_auto
  rw [Hnf]
  try wp_auto
  iapply HΦ
  iexists (bootstrappedWAL.mk cfg.Logger' false w null slice.nil null null), w
  iframe «$r0» Hh Hw H0 Hcid
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  iapply typedPointsto_combine _ _ _ Hcnn
  simp only [TypedPointsto.typedPointstoDef]
  iframe

/-- **`bootstrapStorage(cfg, be, nil, cl)` over the unborn WAL store** (`bootstrap.go:231-240`): `bootstrapNewWAL`
(`bootstrapNewWAL.wp_freshU`), then the record. -/
theorem bootstrapStorage.wp_freshU
    (hMeta : marshalWALMetadata.spec (GF := GF) (hG := hG))
    (hID : membership.RaftCluster.ID.specFrac (GF := GF) (hG := hG))
    (hWALDir : config.ServerConfig.WALDir.spec (GF := GF) (hG := hG))
    (K : SkelK GF) (RH : IProp GF) (cl : Cluster) (id : w64) (γw γd γc γt γa : GName)
    (W : WalUI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (hS : walU.Create.spec W cfg) (hmk : IF_createMOk.law K) (hM : (↑memberUN : CoPset) ⊆ W.M)
    (bkl c : Loc) (bc : bootstrappedCluster)
    (dq dqc : DFrac) (cid : w64) (d0 : DA) (hdb : d0.db ≠ .none) (Hnf : cfg.UnsafeNoFsync' = false)
    (Hwne : cfg.DedicatedWALDir' ≠ []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ zapLoggerOk cfg.Logger' ∗
        c ↦{dq} bc ∗ membership.rcCidAddr bc.cl' ↦{dqc} cid ∗ W.isWalStoreU γw ∗
        memberInvU K RH (W.walHandedU γw) cl id γw γd γc γt γa ∗ bootPreU γd γc d0 }}
      (App (App (App (App (Val (@! bootstrapStorage)) (Val #cfg)) (Val #bkl)) (Val #null)) (Val #c))
    {{ (s : Loc), RET #s;
        ∃ (sto : bootstrappedStorage) (bw : bootstrappedWAL) (h : Loc), s ↦ sto ∗ sto.wal' ↦ bw ∗
          ⌜sto.backend' = bkl ∧ bootWalRecF cfg bw h⌝ ∗ W.walHandleU γw h ∗
          walAbsU γw (1 : Qp).half (.made (walMetaEnc bc.nodeID' cid) [] 0) ∗ snapAvailR γa 0 ∗
          c ↦{dq} bc ∗ membership.rcCidAddr bc.cl' ↦{dqc} cid }} := by
  wp_start as ⟨#Hzlg, Hc, Hcid, Hs, #Hmi, Hb⟩
  wp_auto
  wp_apply (bootstrapNewWAL.wp_freshU hMeta hID hWALDir K RH cl id γw γd γc γt γa W cfg hS hmk hM c bc dq dqc
      cid d0 hdb Hnf Hwne) $$ [Hc Hcid Hs Hb]
    as %w ⟨%bw, %h, Hw, %Hbw, Hh, Hwa, H0, Hc, Hcid⟩
  · iframe Hc Hcid Hs Hb; iframe #
  try wp_auto
  iapply HΦ
  iexists (bootstrappedStorage.mk bkl w), bw, h
  iframe
  ipureintro
  exact ⟨rfl, Hbw⟩

end walk

end Skel
end etcd_dist
end EtcdGrove
end Perennial
