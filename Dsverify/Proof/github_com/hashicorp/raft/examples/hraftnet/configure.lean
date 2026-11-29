/-
`hraftnet.configure`'s proof (vr's `Configure.wp_proof`, `vsrnet/Conf.lean`): for every server
machine of the deployment (a range loop over `d.Servers`) `sendConf` of the drawn size until it is acknowledged, `RetryMs` apart.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.configure
public import Dsverify.Spec.github_com.hashicorp.raft.examples.hraftnet.sendConf
public import Perennial.Proof.time.Link

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.iris.style.nameCheck false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.hraftnet

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]
variable [π : NetProtoGS]

set_option goose.wp.extras true

theorem configure.wp_proof (wp_sendConf : sendConf.spec (GF := GF)) :
    configure.spec (GF := GF) := by
  intro γc v D n hn hns
  wp_start as ⟨#Hd, #Hps, #Hf⟩
  wp_auto
  iunfold hraft_dist.deployRepr at Hd
  icases Hd with ⟨#Hs, -⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  rw [List.length_map] at Hls
  ihave HI : (∃ (k : Nat) (mv : Member), "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ mv ∗
      "%Hk" ∷ ⌜k ≤ D.servers.length⌝ : IProp GF) $$ [i s]
  · iexists 0, _
    iframe
    ipureintro
    omega
  wp_for HI
  wp_if_destruct
  · have hk : k < D.servers.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.servers[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int))) (D.servers.map hraft_dist.Member.val)
      DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    have hcfg : D.cfgA[k]? = some mm.conf := by
      simp [hraft_dist.Deployment.cfgA, hmm]
    ihave #Hps' := Hps
    iunfold confProtos at Hps'
    ihave #Hpa := (BigSepL.bigSepL_lookup (PROP := IProp GF)
      (Φ := fun _ a => addrProto (Gg := hG.goose_globalGS) a (confProto γc D.ns) ackProto) hcfg) $$ Hps'
    (try wp_auto)
    wp_for
    (try wp_auto)
    wp_apply (wp_sendConf γc mm.conf D.ns n hn hns) $$ [$Hpa $Hf] as %ok -
    cases ok
    · simp only [Bool.not_false]
      cleanup_bool_decide
      wp_auto
      wp_apply time.wp_Sleep
      wp_for_post
      iframe
    · simp only [Bool.not_true]
      cleanup_bool_decide
      have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
        rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
      wp_for_post
      iframe
      iexists (k + 1), _
      rw [hwk]
      iframe
      ipureintro
      exact hk
  · (try wp_auto)
    iapply HΦ
    itrivial

end proof

end github_com.hashicorp.raft.examples.hraftnet

end Perennial
