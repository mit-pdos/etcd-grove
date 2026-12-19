/-
**The adapter laws from their callees' specs** (#99, 2026-12-19): `adapterPeer.law` (and the others, as they
are proved) from the specs of the methods it calls, as hypotheses (`hasherAdapter.PeerHashByRev.spec`, ...).
A linking module applies them to the linked results (`<law>_holds`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptionCheckerAdapter
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.hasherAdapter__PeerHashByRev

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.EtcdGrove.CorruptionCheck

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- An entry of `getPeerHashKVs`' result at a positive revision, made read-only, is a peer answer of a
member's vocabulary. -/
theorem peerAnsOk_of_entry (U : w64 → Option (List GoString)) (me rev : w64) (γ : ServerRaftNames)
    (γk : KVNames) (γr : ReadNames) (T : IProp GF) (l : Loc) (hrev : 0 < sint.Z rev) :
    hkvPeerEntry U me (fun _ => hkvMemberAns γ γk) rev l ⊢
      |==> peerAnsOk (memberVocab γ γk γr T) rev l := by
  iintro He
  iunfold hkvPeerEntry at He
  icases He with ⟨%p, %us, Hl, #Heps, %hU, Hcase⟩
  ipersist Hl
  icases Hcase with (⟨%herr, Hrcv⟩ | ⟨%hnil, #Herr⟩)
  · iunfold hkvRespRcvd at Hrcv
    icases Hrcv with ⟨%v, %hd, Hr, Hh, %hnn, #Hans⟩
    ipersist Hr
    ipersist Hh
    iunfold hkvMemberAns at Hans
    ihave Hans' := Hans $$ %(by omega)
    icases Hans' with ⟨#HH, %hhrev, %A, #HA, %hA⟩
    have hrq : (hkvAnsOf v hd).hrev = rev := hhrev (by intro h0; subst h0; simp at hrev)
    imodintro
    iunfold peerAnsOk
    iexists p
    iframe Hl
    iright
    iexists v, hd
    isplitr
    · ipureintro; exact hnn.1
    iframe Hr
    isplitr
    · ipureintro; exact hnn.2
    iframe Hh
    isplitr
    · imodintro
      simp only [memberVocab, hkvAnsOf] at hrq ⊢
      rw [← hrq]
      iexact HH
    · imodintro
      simp only [memberVocab, hkvAnsOf] at hA ⊢
      iunfold peerSeen
      iexists A
      iframe HA
      ipureintro; exact hA
  · imodintro
    iunfold peerAnsOk
    iexists p
    iframe Hl
    ileft
    isplitr
    · ipureintro; exact hnil.1
    imodintro
    simp only [memberVocab]
    iexact Herr

/-- The entries of `getPeerHashKVs`' result, made read-only. -/
theorem peerAnsOk_of_entries (U : w64 → Option (List GoString)) (me rev : w64) (γ : ServerRaftNames)
    (γk : KVNames) (γr : ReadNames) (T : IProp GF) (ls : List Loc) (hrev : 0 < sint.Z rev) :
    ([∗list] l ∈ ls, hkvPeerEntry U me (fun _ => hkvMemberAns γ γk) rev l) ⊢
      |==> [∗list] l ∈ ls, peerAnsOk (memberVocab γ γk γr T) rev l := by
  induction ls with
  | nil =>
    iintro -
    imodintro
    iapply BigSepL.bigSepL_nil.2; iempintro
  | cons l ls ih =>
    iintro H
    icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hl, Hls⟩
    imod peerAnsOk_of_entry U me rev γ γk γr T l hrev $$ Hl with #Hl
    imod ih $$ Hls with Hls
    imodintro
    iapply BigSepL.bigSepL_cons.2
    iframe Hl Hls

/-- `adapterPeer.law` from `hasherAdapter.PeerHashByRev`'s spec. -/
theorem adapterPeer.law_of
    (hPH : hasherAdapter.PeerHashByRev.spec (GF := GF) (hG := hG)) :
    adapterPeer.law (GF := GF) := by
  intro s cl lg U cid me et tm rt h γ γk γr Th Tr
  iintro #Hpkg #Hcc #Hcl #HU #Hcid #Hme #Hlg #Hzl #Hrt #HrtOk #Het #Htm #Hpeers
  iunfold hasherPeerOk
  iexists hasherAdapter.ty, #(hasherAdapter.mk s h)
  isplitr
  · ipureintro; rfl
  iintro !> %rev %hrev %Φ !> HT HΦ
  simp only [memberVocab]
  icases HT with ⟨Hlr, HTh, HTr⟩
  iapply wp_fupd
  wp_apply (hPH (hasherAdapter.mk s h) cl lg U cid me et tm rt (fun _ => hkvMemberAns γ γk) rev)
    $$ [Hlr] as %sl ⟨Hlr, %ls, Hsl, Hents⟩
  · iframe #; iframe Hlr
  imod peerAnsOk_of_entries U me rev γ γk γr iprop(srvLgReader s ∗ Th ∗ Tr) ls hrev $$ Hents with Hents
  imodintro
  iapply HΦ
  iframe Hlr HTh HTr
  iexists ls
  iframe

end Perennial.EtcdGrove.CorruptionCheck

end
