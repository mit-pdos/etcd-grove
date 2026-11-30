/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.Tracer.flushReply`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__flushReply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__reportReply
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TxDefs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (aeReq aeResp rvReq rvResp pvReq pvResp tnReq respAnn ChanAnn isHb errNotIn unexpCmd)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions] [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

set_option goose.wp.extras true

theorem Tracer.flushReply.wp_proof (wp_reportReply : Tracer.reportReply.spec (GF := GF))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    Tracer.flushReply.spec (GF := GF) := by
  intro t tc γa
  wp_start as #Ht
  ihave #Ht' := Ht
  iunfold isTracer at Ht'
  icases Ht' with ⟨%s, %ch, %rm, %fm, -, -, -, -, -, -, #Hfm, #Hfl⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Lock fm (replyInv t tc) as ⟨Hown, Hinv⟩
  · iexact Hfl
  iunfold replyInv at Hinv
  icases Hinv with ⟨%f, Hf, Hcell⟩
  try wp_auto
  iunfold flightCell at Hcell
  icases Hcell with (⟨%Hn, HR⟩ | ⟨%rpc, %inC, %outC, %γi, %γo, %Pin, %Pout, %Hnn, #Hfp, #Hin, #Hout, Hw⟩)
  · subst Hn
    try wp_auto
    wp_apply wp_Unlock fm (replyInv t tc) $$ [Hown Hf HR]
    · iframe Hfl Hown
      inext
      iunfold replyInv
      iexists _
      iframe Hf
      iunfold flightCell
      ileft
      iframe HR
      ipureintro; rfl
    try wp_auto
    iapply HΦ
    itrivial
  · ihave #Hfp' := Hfp
    iStructNamed Hfp'
    rw [decide_eq_false Hnn]
    wp_auto_lc 1
    wp_apply_core (chan.wp_select_nonblocking_alt [iprop(True)]
      iprop((∀ b : Bool, True -∗ Φ #b) ∗ «$res0_ptr» ↦ (Perennial.zero_val Bool) ∗ t_ptr ↦ t ∗
        sync.ownMutex fm ∗ t.[Tracer, go!"flight"] ↦ f ∗ f_ptr ↦ f ∗
        (∀ resp, Pin resp ={⊤}=∗ replyStep tc rpc resp iprop(Pout resp ∗ tc.flightR null)))) $$ [Hlc1] [HΦ «$res0» t Hown Hf f Hw]
    · isplitl
      · iintro ⟨HΦ, Hres, Ht0, Hown, Hf, Hfv, Hw⟩
        simp only [chan.nonblockingAltClausePre]
        iexists github_com.hashicorp.raft.RPCResponse, inferInstance, inferInstance, inferInstance, inferInstance, inC, γi
        isplitr
        · ipureintro; rfl
        isplitr
        · iapply is_bag_is_chan $$ Hin
        iapply bag_nb_recv_au_alt γi inC Pin _ _ $$ Hlc1 Hin
        isplit
        · inext
          iintro %resp Hp
          wp_auto
          imod Hw $$ Hp with Hstep
          wp_apply wp_reportReply t tc γa rpc resp _ $$ [$Ht $Hstep] as ⟨HPo, HR⟩
          try wp_auto
          wp_apply (wp_bag_send γo outC resp Pout) $$ [$Hout $HPo]
          try wp_auto
          wp_apply wp_Unlock fm (replyInv t tc) $$ [Hown Hf HR]
          · iframe Hfl Hown
            inext
            iunfold replyInv
            iexists _
            iframe Hf
            iunfold flightCell
            ileft
            iframe HR
            ipureintro; rfl
          try wp_auto
          iapply HΦ
          itrivial
        · iframe
      · iapply BigSepL2.bigSepL2_nil.2
        iempintro
    · iframe
    iintro ⟨HΦ, Hres, Ht0, Hown, Hf, Hfv, Hw⟩ -
    wp_auto
    wp_apply wp_Unlock fm (replyInv t tc) $$ [Hown Hf Hw]
    · iframe Hfl Hown
      inext
      iunfold replyInv
      iexists _
      iframe Hf
      iunfold flightCell
      iright
      iexists rpc, inC, outC, γi, γo, Pin, Pout
      iframe Hfp Hin Hout Hw
      ipureintro; exact Hnn
    try wp_auto
    iapply HΦ
    itrivial

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
