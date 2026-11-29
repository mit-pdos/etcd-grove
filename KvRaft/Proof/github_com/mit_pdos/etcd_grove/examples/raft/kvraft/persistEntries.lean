/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/raft/kvraft/persistEntries.lean`. Lean-first (no
Rocq counterpart): `Replica.persist.wp_proof` (`persist.spec`), with the image written
`entriesImg M prevCommit` (`imgSetHardState M (entriesHS M prevCommit)`, `entriesHardState` then
`encodeWith`) instead of `M`: a file `openStorage` accepts that holds every durable state `M` holds,
with a commit at most `M`'s (`ContractLemmas.lean`). The image itself is unchanged; the file's contents
recorded in the writer's half are the image written.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.persistEntries
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.encodeWith
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.entriesHardState
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Stats__add
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.lib.durable.Write
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.PersistLemmas
public import KvRaft.Proof.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.ContractLemmas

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

theorem persistEntries.wp_proof
    (wp_entriesHardState : entriesHardState.spec (GF := GF) (hG := hG))
    (wp_encodeWith : encodeWith.spec (GF := GF) (hG := hG))
    (wp_Write : github_com.mit_pdos.etcd_grove.examples.lib.durable.Write.spec (GF := GF) (hG := hG))
    (wp_add : Stats.add.spec (GF := GF) (hG := hG)) :
    persistEntries.spec (GF := GF) (hG := hG) := by
  intro γ vs dir id r n st sts sq ms γs ph q pc
  wp_start as ⟨#Hrep, Hrun⟩
  ihave #Hrep' := Hrep
  iunfold isReplica at Hrep'
  iNamed Hrep'
  ihave #Hdur : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.durable
    $$ []
  · iPkgInit
  try wp_auto
  wp_apply (lc := 2) sync.Mutex.wp_Lock _ _ $$ [$Hdmu] as ⟨Hlocked, HR⟩
  iunfold kdDmuInv at HR
  iNamed HR
  icases Hlive with ⟨%S, %o, %pz, Hwr, %HMok, #Hcert, %Hfb, Hph⟩
  icases Hcpm with ⟨%qc, Hcpm⟩
  -- the pending batch: what the write takes, what it leaves, and the phase after it
  ihave Hpz : iprop(∃ pb : Option (GName × RaftState × Qp), kdRunKeep γ n q pb ∗ ⌜pbQ q pb = q⌝ ∗
      ⌜StorageHolds (pbTarget S pb) (kdContents (some M))⌝ ∗ kdPendIn γ id n S pb ∗
      (kdPendOut pb -∗ ∃ pz', kdPhaseInv γ id n ph.ph (pbTarget S pb) M pz')) $$ [Hph Hrun]
  · cases pz with
    | idle =>
      iunfold kdPhaseInv at Hph
      icases Hph with ⟨Hph, %HSM⟩
      iexists none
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
    | waiting st0 st0' ms0 γb0 =>
      iunfold kdPhaseInv at Hph
      icases Hph with ⟨Hph, #Hsv0, Henter, %Hst0⟩
      iexists some (γb0, st0'.durable, q)
      isplitr
      · iunfold kdRunKeep; iempintro
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact Hst0.2
      isplitl [Henter Hrun]
      · iunfold kdPendIn
        iexists st0, st0', ms0
        iframe Henter Hrun Hsv0
        ipureintro; exact ⟨Hst0.1, rfl⟩
      iintro Hout
      iexists KdPhase.fired γb0
      rw [show pbTarget S (some (γb0, st0'.durable, q)) = st0'.durable from rfl]
      simp only [kdPhaseInv]
      rw [show kdPendOut (GF := GF) (some (γb0, st0'.durable, q)) =
        iprop(∃ R : IProp GF, savedPropOwn γb0 DFrac.discard R ∗ R) from rfl]
      iframe Hph
      isplitl [Hout]
      · iexact Hout
      ipureintro; exact Hst0.2
    | fired γb0 =>
      iunfold kdPhaseInv at Hph
      icases Hph with ⟨Hph, HR, %HSM⟩
      iexists none
      isplitl [Hrun]
      · iunfold kdRunKeep; iexact Hrun
      isplitr
      · ipureintro; rfl
      isplitr
      · ipureintro; exact HSM
      isplitr
      · iunfold kdPendIn; iempintro
      iintro -
      iexists KdPhase.fired γb0
      rw [show pbTarget S none = S from rfl]
      simp only [kdPhaseInv]
      iframe Hph
      isplitl [HR]
      · iexact HR
      ipureintro; exact HSM
  icases Hpz with ⟨%pb, Hkeep, %HpbQ, %HSM', Hpend, Hpost⟩
  try wp_auto
  -- the image written: `M` with `entriesHardState`'s hard state
  wp_apply wp_entriesHardState ip M pc $$ [$Hpkg $Himage] as %hq ⟨#Hhq, Himage⟩
  ihave #HhqO : hsOpt hq (entriesHS M pc) $$ []
  · iunfold hsOpt; iright; iexact Hhq
  try wp_auto
  wp_apply wp_encodeWith st ip hq M (entriesHS M pc) $$ [$Hpkg $Himg $Himage $HhqO]
    as %sl ⟨Hsl, -, Himage⟩
  have HMok' := entriesImg_ok M pc HMok
  have HSM'' := entriesImg_holds M pc _ HSM'
  ihave #Hcert' : kdSnapCert γ (entriesImg M pc).snap $$ []
  · rw [show (entriesImg M pc).snap = M.snap from rfl]; iexact Hcert
  ihave %Hsll := ownSlice_len $$ Hsl
  have Hdl : (encStor (entriesImg M pc)).length < 2 ^ 63 := by obtain ⟨h1, -⟩ := Hsll; rw [h1]; word
  wp_apply wp_bytes_to_string sl (encStor (entriesImg M pc)) (DFrac.own 1) $$ [$Hsl] as -
  try wp_auto
  rw [← Hdf.2]
  wp_apply (wp_Write ph.fl.γd ph.fl.df ph.fl.fR qc (encStor (entriesImg M pc)) Hdf.1 Hdl) $$ Hdur Hos
    HosS Hdi Hdh Hcpm [r Hwr Hlc1 Hlc2 Hkeep Hpend Hpost Hlocked Himage Hmeta Hic His Hcm HΦ]
  iapply kd_writeAU γ id n ph q S o (entriesImg M pc) pb _ HMok' HSM'' $$ HfInv Harm Hwr Hlc1 Hlc2 Hkeep
    Hcert' Hpend
  iintro Hwr Hrun Hout Hdh Hcpm
  rw [HpbQ]
  ihave ⟨%pz', Hph⟩ := Hpost $$ Hout
  try wp_auto
  wp_apply wp_add sts _ (by decide) (by decide) $$ [$Hpkg $Hstats]
  try wp_auto
  wp_apply sync.Mutex.wp_Unlock _ _ $$ [$Hdmu $Hlocked Himage Hmeta Hic His Hcm Hdh Hcpm Hwr Hph]
  · inext
    iunfold kdDmuInv
    iexists ip, M, fz
    iframe Himg Himage Hmeta Hic Hfz His Hcm Hdh
    isplitr
    · ipureintro; exact Hfzc
    isplitl [Hcpm]
    · iexists qc; iexact Hcpm
    iexists pbTarget S pb, some (entriesImg M pc), pz'
    iframe Hwr Hcert Hph
    ipureintro; exact ⟨HMok, fun f hf => by cases hf; exact entriesImg_commit_le M pc⟩
  try wp_auto
  iapply HΦ
  iframe Hrun

end proof

end kvraft
end EtcdGrove
end Perennial
