/-
The proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapRaftFromWAL.lean` (bootstrap restart S3,
2026-11-30): `bwal.MemoryStorage()` (the restart arm, sized), the metadata's node id read, and the record
with `raftConfig`'s configuration, its peers nil. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapRaftFromWAL
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.raftConfig

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts] [go_gctx : GoGlobalContext]

/-- `raftConfig`'s configuration is a restarted node's (`rnRestartCfg`), for a valid id and election
timeout. -/
private theorem raftCfgOf_restart (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (bv : bootstrappedRaft) (s : Loc) (lok : GoInterfaceOk)
    (hlg : bv.lg' ≠ null) (hs : bv.storage' = s) (h0 : id ≠ W64 0)
    (h1 : id ≠ W64 18446744073709551615) (h2 : id ≠ W64 18446744073709551614)
    (he : 1 < sint.Z cfg.ElectionTicks') :
    rnRestartCfg bv (raftCfgOf cfg id s lok) lok [] := by
  subst hs
  have hsn : memStorIface bv.storage' ≠ interface.nil := by simp [memStorIface, interface.mkOk]
  have hl : (interface.ok lok : GoInterface) ≠ interface.nil := by simp
  have hv : ConfigValid (raftCfgOf cfg id bv.storage' lok) := by
    simp only [ConfigValid, raftCfgOf]
    refine ⟨h0, h1, h2, ⟨by decide, by
      have : sint.Z (W64 1) = 1 := by decide
      omega⟩, hsn, by decide, Or.inl rfl, hl, Or.inl rfl⟩
  refine ⟨hlg, hv, rfl, rfl, ?_, rfl, rfl, rfl, Or.inr (by simp [raftCfgOf]), ?_, rfl, rfl, rfl, rfl⟩
  · simp only [raftCfgOf]; decide
  · simp only [raftCfgOf]; decide

end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem bootstrapRaftFromWAL.wp_proof
    (hMS : bootstrappedWAL.MemoryStorage.spec (GF := GF) (hG := hG))
    (hCfg : raftConfig.spec (GF := GF) (hG := hG)) :
    bootstrapRaftFromWAL.spec (GF := GF) (hG := hG) := by
  intro cfg w dq bw dqm mt σ cs sdq edq
  wp_start as ⟨%Hp, %Hσ, #Hzlg, Hw, Hm, Hsnap, #Hst, Hents⟩
  obtain ⟨he, h0, h1, h2⟩ := Hp
  obtain ⟨hidx, hlast, hb0⟩ := Hσ
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hzlg
  wp_auto
  ipersist cfg
  ihave #Hcf := cfg
  iStructNamedSuffix Hcf "F"
  try wp_auto
  -- `s := bwal.MemoryStorage()`
  wp_apply (hMS true w dq bw σ cs sdq edq hidx hlast hb0) $$ [Hw Hsnap Hents]
    as %ms %γs ⟨Hw, Hsnap, Hents, %Hsz, #Hlock, Hrest⟩
  · iframe Hw Hsnap Hents; iframe #
  try wp_auto
  -- `bwal.meta.nodeID`
  icases typedPointsto_not_null_dup _ _ _ $$ Hw with ⟨Hw, %Hwnn⟩
  iStructNamedPrefix Hw "W"
  icases typedPointsto_not_null_dup _ _ _ $$ Hm with ⟨Hm, %Hmnn⟩
  iStructNamedPrefix Hm "T"
  try wp_auto
  -- `raftConfig(cfg, uint64(bwal.meta.nodeID), s)`
  wp_apply (hCfg cfg mt.nodeID' ms) as %cfgl ⟨%lok, Hcv, %Hlty, #Hlok⟩
  try (· iframe #)
  try wp_auto
  ihave Hw : (w ↦{dq} bw : IProp GF) $$ [Wlg WhaveWAL Ww Wst Wents Wsnapshot Wmeta']
  · iapply typedPointsto_combine _ _ _ Hwnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  ihave Hm : (bw.meta' ↦{dqm} mt : IProp GF) $$ [TnodeID TclusterID]
  · iapply typedPointsto_combine _ _ _ Hmnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  iapply HΦ
  iexists (bootstrappedRaft.mk cfg.Logger' (cfg.TickMs' * W64 1000000) slice.nil cfgl ms)
  iframe
  iunfold bootRaftBuiltR
  iexists raftCfgOf cfg mt.nodeID' ms lok, lok, γs
  iframe
  isplitr
  · ipureintro
    exact ⟨raftCfgOf_restart cfg mt.nodeID' _ ms lok Hlgnn rfl h0 h1 h2 he, rfl, rfl, rfl⟩
  isplitr
  · iexact Hlok
  isplitr
  · ipureintro; exact Hlty
  isplitr
  · iexact Hlock
  isplitr
  · ipureintro; exact Hsz
  iapply ownSlice_nil

end proof

end EtcdGrove
end Perennial
