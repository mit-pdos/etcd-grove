/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/Replica__persist.lean`. Lean-first (no Rocq
counterpart). Under `dmu`: the image `M` encoded and written with the bodied `durable.Write` (over fsExt),
whose atomic updates are `kd_writeAU`'s (`PersistLemmas.lean`), with no pending batch (`dmu`'s phase is
`idle`; 2026-11-29, #66: until then a pending batch moved into the file's invariant and was entered).
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Replica__persist
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Storage__encode
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Stats__add
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.lib.durable.Write
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.PersistLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace kvraft

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [go.IntoValInj GoString] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [durable_sem : github_com.mit_pdos.etcd_grove.examples.lib.durable.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

theorem Replica.persist.wp_proof
    (wp_encode : Storage.encode.spec (GF := GF) (hG := hG))
    (wp_Write : github_com.mit_pdos.etcd_grove.examples.lib.durable.Write.spec (GF := GF) (hG := hG))
    (wp_add : Stats.add.spec (GF := GF) (hG := hG)) :
    Replica.persist.spec (GF := GF) (hG := hG) := by
  intro γ vs dir id r n st sts sq ms γs ph q
  wp_start as ⟨#Hrep, Hrun⟩
  ihave #Hrep' := Hrep
  iunfold isReplica at Hrep'
  iNamed Hrep'
  ihave #Hdur : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.durable
    $$ []
  · iPkgInit
  try wp_auto
  wp_apply (lc := 2) sync.Mutex.wp_Lock _ _ _ $$ [$Hdmu] as ⟨Hlocked, HR⟩
  iunfold kdDmuInv at HR
  iNamed HR
  icases Hlive with ⟨%S, %o, %pz, Hwr, %HMok, #Hcert, %Hfb, Hph⟩
  icases Hcpm with ⟨%qc, Hcpm⟩
  -- no batch pending (`dmu` free: `KdPhase.idle`)
  cases pz
  iunfold kdPhaseInv at Hph
  icases Hph with ⟨Hph, %HSM⟩
  ihave Hpz : iprop(∃ pb : Option (GName × RaftState × Qp), kdRunKeep γ n q pb ∗ ⌜pbQ q pb = q⌝ ∗
      ⌜StorageHoldsTV (pbTarget S pb) (kdContents (some M))⌝ ∗ kdPendIn γ id n S pb ∗
      (kdPendOut pb -∗ ∃ pz', kdPhaseInv γ id n ph.ph (pbTarget S pb) M pz')) $$ [Hph Hrun]
  · iexists none
    isplitl [Hrun]
    · iunfold kdRunKeep; iexact Hrun
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; exact HSM
    isplitr
    · iunfold kdPendIn; iempintro
    iintro -
    iexists KdPhase.idle
    rw [show pbTarget S none = S from rfl]
    simp only [kdPhaseInv]
    iframe Hph
    ipureintro; exact HSM
  icases Hpz with ⟨%pb, Hkeep, %HpbQ, %HSM', Hpend, Hpost⟩
  try wp_auto
  wp_apply wp_encode st ip M $$ [$Hpkg $Himg $Himage] as %sl ⟨Hsl, -, Himage⟩
  ihave %Hsll := ownSlice_len $$ Hsl
  have Hdl : (encStor M).length < 2 ^ 63 := by obtain ⟨h1, -⟩ := Hsll; rw [h1]; word
  wp_apply wp_bytes_to_string sl (encStor M) (DFrac.own 1) $$ [$Hsl] as -
  try wp_auto
  rw [← Hdf.2]
  wp_apply (wp_Write ph.fl.γd ph.fl.df ph.fl.fR qc (encStor M) Hdf.1 Hdl) $$ Hdur Hos HosS Hdi Hdh Hcpm
    [r Hwr Hlc1 Hlc2 Hkeep Hpend Hpost Hlocked Himage Hmeta Hic His Hcm HΦ]
  iapply kd_writeAU γ id n ph q S o M pb _ HMok HSM'.holds $$ HfInv Harm Hwr Hlc1 Hlc2 Hkeep Hcert Hpend
  iintro Hwr Hrun Hout Hdh Hcpm
  rw [HpbQ]
  ihave ⟨%pz', Hph⟩ := Hpost $$ Hout
  try wp_auto
  wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
  try wp_auto
  wp_apply sync.Mutex.wp_Unlock _ _ _ $$ [$Hdmu $Hlocked Himage Hmeta Hic His Hcm Hdh Hcpm Hwr Hph]
  · inext
    iunfold kdDmuInv
    iexists ip, M, fz
    iframe Himg Himage Hmeta Hic Hfz His Hcm Hdh
    isplitr
    · ipureintro; exact Hfzc
    isplitl [Hcpm]
    · iexists qc; iexact Hcpm
    iexists pbTarget S pb, some M, pz'
    iframe Hwr Hcert Hph
    ipureintro; exact ⟨HMok, fun f hf => by cases hf; exact ⟨HMok.1, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩⟩
  try wp_auto
  iapply HΦ
  iframe Hrun

end proof

end kvraft
end EtcdGrove
end Perennial
