/- Lean-first (no Rocq counterpart).

# The keep slot's allocation at a member's boot (P4-4, `notes/etcd-crash-t7.md` § "P4-4")

What P4's boot does before it calls `NewServer` by the crash-aware law (`NewServer.crashAware_dist.law`):

* `wal_bootRes_splitK`: the WAL's fresh slot `wal.bootRes` is the law's `wal.bootResK` and the WAL area's keep
  `srvWalKeep h` (at some open-WAL witness `h` over the fresh area: `srvKeepAt`'s `.first` phases constrain only
  `h.dir`; the callee re-picks `h` when it moves the phase);
* `srvKeepFirst_alloc`: a first start's slot, allocated at `.first false false false` from the WAL's fresh slot,
  raft's initial state and vacancy (armed: `nodeVacant_arm`, the vacancy for the law, the crash token for the slot)
  and the snapshot directory's empty map (`memberSlice`'s rows), with the slot's crash token for the crash handler;
* `srvKeepRestart_alloc` (P4-5): a restart's slot at `.restart false false` (raft's state and the vacancy's crash
  token, the snapshot keep, the spine, the closed backend's keep).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewServerDistCanonical
public import Proof.go_etcd_io.raft.v3.InvNodeRule

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The WAL's fresh slot, its area's crash keep split out**: `wal.bootRes cfg` (the member's fresh areas) is the
law's `wal.bootResK cfg` (the same rows, the data directory at the WAL area's instances, but the area's crash token)
and the area's keep `srvWalKeep h` (`walInv` and `osSharedInv` out of the persistent `walAreaOk`, and the crash
token), at an open-WAL witness `h` over the fresh area whose other names are arbitrary. -/
theorem wal_bootRes_splitK (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    wal.bootRes (GF := GF) cfg ⊢
      wal.bootResK cfg ∗ ∃ h : WalH GF, ⌜h.dir = srvWalDirOf cfg.DataDir'⌝ ∗ srvWalKeep h := by
  iintro Hb
  icases (wal.bootRes_iff cfg).1 $$ Hb with ⟨%hw, Ha⟩
  iunfold memberAreasFresh at Ha
  icases Ha with ⟨%a, Hf, %jd, %nh, %hd, Hd⟩
  iunfold walAreaFreshA at Hf
  icases Hf with ⟨%hf, #Hok, Hdur, Hp, Hres, Hcp, Hut, Hct, Hab⟩
  iunfold wal.bootResK
  isplitr [Hct]
  · isplitr
    · ipureintro; exact hw
    icases Hd with ⟨#Hosi, #Hsh, #Habv, Hdp, Hdcp, Hdn⟩
    isplitr [Hdp Hdcp Hdn]
    · iunfold walAreaFreshK
      iexists a
      iframe Hok Hdur Hp Hres Hcp Hut Hab
      ipureintro; exact hf
    · iunfold dataAreaFresh
      iexists a.ext, a.semOk, a.has, a.R, jd, nh
      iframe Hosi Hsh Habv Hdp Hdcp Hdn
      ipureintro; exact ⟨hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  · iexists (WalH.mk a inferInstance default ⟨default, default, 0⟩ [] default : WalH GF)
    isplitr
    · ipureintro; exact hf.1
    iunfold srvWalKeep
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hwi, -, #Hsh, -⟩
    iframe Hwi Hct Hsh

/-- **A first start's keep slot** (P4's fresh boot, before `NewServer`): from the slot's two credits, the WAL's
fresh slot, raft's initial durable state and vacancy and the snapshot directory's empty map, the law's rows (the
WAL's `wal.bootResK`, the armed vacancy `nodeVacantA`), the slot at `.first false false false` with half of its
phase, and the slot's crash token (the crash handler's: `memberKeepS_of_srvKeepInv`). -/
theorem srvKeepFirst_alloc (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γ : SrvRaft) (id : w64)
    (γd : GName) (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (E : CoPset) :
    £ 2 ∗ wal.bootRes (GF := GF) cfg ∗ raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id ∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit) ⊢ |={E}=>
      wal.bootResK cfg ∗ (∃ x, nodeVacantA γ.cl id x) ∗
      ∃ γph γt, srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id cfg.DataDir' γd RaftState.init Kb Kbc kr γph γt
          hG.goose_localGS ∗
        srvKeepPh γph (1 : Qp).half (.first false false false) ∗ token (GF := GF) γt := by
  iintro ⟨Hlc, Hb, Hrs, Hv, Hm⟩
  icases wal_bootRes_splitK cfg $$ Hb with ⟨Hb, %h, %hdir, Hwk⟩
  imod nodeVacant_arm γ.cl id E $$ Hv with ⟨%x, Hva, Hct⟩
  imod srvKeepInv_alloc (lctx := hG.goose_localGS.goose_go_local_context) γ id cfg.DataDir' γd RaftState.init Kb Kbc kr
    hG.goose_localGS (.first false false false) E $$ Hlc [Hwk Hrs Hct Hm] with ⟨%γph, %γt, Hinv, Hph, Htk⟩
  · simp only [srvKeepAt, Bool.false_eq_true, ite_false]
    iexists h, (⟨⟨h, default, default, default, default, default⟩, default, x, default, fun _ => iprop(True)⟩ :
      WalNamesK GF), default
    iframe Hwk Hrs Hm
    isplitr
    · ipureintro; exact hdir
    iexists x; iexact Hct
  imodintro
  iframe Hb
  isplitl [Hva]
  · iexists x; iexact Hva
  iexists γph, γt
  iframe Hinv Hph Htk

/-- **A restart's keep slot** (P4's restart boot, before `NewServer`; P4-5): from the slot's two credits, the image's
raft state `S` with the vacancy's crash token (`nodeVacant_arm`'s), the snapshot directory's keep, the durable spine
and the closed backend's keep at the restart's witnesses `k` (whose facts and key the caller gives), the slot at
`.restart false false` (raft not yet moved, the backend closed) with half of its phase, and the slot's crash token.
No WAL area keep: before `newRaftNode` the slot holds none (`srvKeepAt`). -/
theorem srvKeepRestart_alloc (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (S : RaftState)
    (Kb Kbc : SrvKN GF → IProp GF) (kr : SrvKeepKey GF) (k : SrvKN GF) (x : CrashNames) (E : CoPset)
    (hk : srvKNOk γ id dd k) (hkr : kr (.restart false false) k) :
    £ 2 ∗ raftState γ.cl id S ∗ nodeCrashTok γ.cl id x ∗ srvSnapKeepK k dd ∗
      osSpineDur k.jd [go!"member", go!"snap"] k.J ∗ Kbc k ⊢ |={E}=>
      ∃ γph γt, srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd S Kb Kbc kr γph γt
          hG.goose_localGS ∗
        srvKeepPh γph (1 : Qp).half (.restart false false) ∗ token (GF := GF) γt := by
  iintro ⟨Hlc, Hrs, Hct, Hsn, Hsp, Hkc⟩
  imod srvKeepInv_alloc (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd S Kb Kbc kr
    hG.goose_localGS (.restart false false) E $$ Hlc [Hrs Hct Hsn Hsp Hkc] with ⟨%γph, %γt, Hinv, Hph, Htk⟩
  · simp only [srvKeepAt, Bool.false_eq_true, ite_false]
    iexists k
    isplitr
    · ipureintro; exact ⟨hk, hkr⟩
    iframe Hsn Hsp Hkc Hrs
    iexists x; iexact Hct
  imodintro
  iexists γph, γt
  iframe Hinv Hph Htk

end alloc

end EtcdGrove
end Perennial

end
