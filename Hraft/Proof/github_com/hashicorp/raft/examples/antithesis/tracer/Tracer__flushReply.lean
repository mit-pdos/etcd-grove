/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.Tracer.flushReply`'s proof.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__flushReply
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__reportReply
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TxDefs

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
  intro t tc γa dl P'
  wp_start as ⟨#Ht, Hd, Hfa⟩
  ihave ⟨%fm, %γd, #Hfm, ⟨%γHfl, #Hfl⟩, Hd⟩ := flush_open t tc γa dl $$ [$Ht $Hd]
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Lock _ fm (replyInv t tc γd) as ⟨Hown, Hinv⟩
  · iexact Hfl
  iunfold replyInv at Hinv
  icases Hinv with ⟨%f, Hf, Hcell⟩
  try wp_auto
  iunfold flightCell at Hcell
  icases Hcell with (⟨%Hn, HR⟩ | ⟨%rpc, %inC, %outC, %γi, %γo, %Pin, %Pout, %Hnn, %Hcp, Hg, #Hfp, #Hin, Hrcv, Hout, Hcr, Hw⟩)
  · subst Hn
    imod nullCell_step tc γd P' $$ [$HR $Hfa] with ⟨HR, HP⟩
    imod nullCell_flush tc γd dl $$ [$HR $Hd] with ⟨HR, Hd⟩
    try wp_auto
    wp_apply wp_Unlock _ fm (replyInv t tc γd) $$ [Hown Hf HR]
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
    iframe HP
    iapply dlTok_close t tc fm γd dl true $$ [$Hfm $Hfl Hd]
    icases Hd with (%h | ⟨Hg, Hi⟩)
    · ileft; ipureintro; exact h
    · iright; iframe Hg; iright; iexact Hi
  · ihave #Hfp' := Hfp
    iStructNamed Hfp'
    rw [decide_eq_false Hnn]
    imod flushArg_flight tc P' γi $$ [$Hfa $Hcr] with Hx
    iunfold flushSent at Hx
    wp_auto_lc 1
    wp_apply_core (chan.wp_select_nonblocking_alt
      [iprop(spscConsumer (V := github_com.hashicorp.raft.RPCResponse) γi [] ∗ (tc.cellR (some γi) ∗ P'))]
      iprop((∀ b : Bool, (⌜dl = false⌝ ∨ dlTok t tc b) ∗ P' -∗ Φ #b) ∗ «$res0_ptr» ↦ (Perennial.zero_val Bool) ∗ t_ptr ↦ t ∗
        sync.ownMutex γHfl fm ∗ t.[Tracer, go!"flight"] ↦ f ∗ f_ptr ↦ f ∗
        (∀ resp, Pin resp -∗ tc.cellR (some γi) -∗
          spscConsumer (V := github_com.hashicorp.raft.RPCResponse) γi [resp] -∗ |={⊤}=>
          replyStep t tc rpc resp iprop(Pout resp ∗ tc.flightR null ∗ tc.cellR none)) ∗
        github_com.hashicorp.raft.respCh γo outC Pout ∗ ghostVar γd (1 : Qp).half false ∗
        (⌜dl = false⌝ ∨ ghostVar γd (1 : Qp).half false))) $$ [Hlc1 Hrcv Hx] [HΦ «$res0» t Hown Hf f Hw Hout Hg Hd]
    · isplitl
      · iintro ⟨HΦ, Hres, Ht0, Hown, Hf, Hfv, Hw, Hout, Hg, Hd⟩
        simp only [chan.nonblockingAltClausePre]
        iexists github_com.hashicorp.raft.RPCResponse, inferInstance, inferInstance, inferInstance, inferInstance, inC, γi.chanName
        isplitr
        · ipureintro; rfl
        isplitr
        · iunfold isSpsc at Hin; icases Hin with ⟨$, -⟩
        iapply spsc_nb_recv_au_flush γi inC (fun _ v => Pin v) iprop(tc.cellR (some γi) ∗ P')
          (fun r => iprop((spscProducer (V := github_com.hashicorp.raft.RPCResponse) γi [r] ={⊤}=∗ tc.cellR (some γi)) ∗
            (tc.cellR none ={⊤}=∗ tc.cellR none ∗ P'))) _ _ Hcp
          $$ Hlc1 Hin Hrcv Hx
        isplit
        · inext
          iintro %resp Hp Hcu Hx
          wp_auto
          imod flushSent_recv tc P' γi $$ Hx with ⟨Hcr, Hx⟩
          imod Hw $$ Hp Hcr Hcu with Hstep
          wp_apply wp_reportReply t tc γa rpc resp _ $$ [$Ht $Hstep] as ⟨HPo, HR⟩
          try wp_auto
          iunfold github_com.hashicorp.raft.respCh at Hout
          icases Hout with ⟨#Hosp, Hopr⟩
          wp_apply (wp_spsc_send γo outC (fun _ v => Pout v) (fun _ => iprop(False)) [] resp) $$ [$Hosp $Hopr $HPo] as -
          try wp_auto
          icases HR with ⟨HR, Hcn⟩
          imod flushArg_close tc P' $$ [$Hx $Hcn] with ⟨Hcn, HP⟩
          ihave HR := nullCell_of tc γd $$ [$Hg $HR $Hcn]
          imod nullCell_flush tc γd dl $$ [$HR $Hd] with ⟨HR, Hd⟩
          wp_apply wp_Unlock _ fm (replyInv t tc γd) $$ [Hown Hf HR]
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
          iframe HP
          iapply dlTok_close t tc fm γd dl true $$ [$Hfm $Hfl Hd]
          icases Hd with (%h | ⟨Hg, Hi⟩)
          · ileft; ipureintro; exact h
          · iright; iframe Hg; iright; iexact Hi
        · iintro Hc HP
          iframe
      · iapply BigSepL2.bigSepL2_nil.2
        iempintro
    · iframe
    iintro ⟨HΦ, Hres, Ht0, Hown, Hf, Hfv, Hw, Hout, Hg, Hd⟩ Hnr
    ihave ⟨⟨Hrcv, Hcr, HP⟩, -⟩ := BigSepL.bigSepL_cons.1 $$ Hnr
    wp_auto
    wp_apply wp_Unlock _ fm (replyInv t tc γd) $$ [Hown Hf Hcr Hw Hrcv Hout Hg]
    · iframe Hfl Hown
      inext
      iunfold replyInv
      iexists _
      iframe Hf
      iunfold flightCell
      iright
      iexists rpc, inC, outC, γi, γo, Pin, Pout
      iframe Hfp Hin Hrcv Hout Hcr Hw Hg
      ipureintro; exact ⟨Hnn, Hcp⟩
    try wp_auto
    iapply HΦ
    iframe HP
    iapply dlTok_close t tc fm γd dl false $$ [$Hfm $Hfl Hd]
    icases Hd with (%h | Hg)
    · ileft; ipureintro; exact h
    · iright; iframe Hg; ileft; ipureintro; rfl

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
