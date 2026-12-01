/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper ls): `tracer.tracedLogs.DeleteRange`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedLogs__DeleteRange
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__beforeWrite
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__raftOrNil
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evLogDelete
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Begin
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__End
public import Dsverify.Spec.github_com.hashicorp.raft.Raft__CommitIndex

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (logPeek logPeek_read StableOp LogOp StableAbs LogAbs isStableStore isLogStore storeN)
open github_com.hashicorp.raft.proto (RLog)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

set_option goose.wp.extras true

theorem tracedLogs.DeleteRange.wp_proof (wp_beforeWrite : Tracer.beforeWrite.spec (GF := GF))
    (wp_raftOrNil : Tracer.raftOrNil.spec (GF := GF)) (wp_evLogDelete : evLogDelete.spec (GF := GF))
    (wp_CommitIndex : github_com.hashicorp.raft.Raft.CommitIndex.spec (GF := GF) (hG := hG))
    (wp_Begin : Sink.Begin.spec (GF := GF)) (wp_End : Sink.End.spec (GF := GF)) :
    tracedLogs.DeleteRange.spec (GF := GF) := by
  intro s tc x own Wl Ar Cl main mn mx tid
  wp_start as ⟨#Hts, %Hmx, Htok, #Hpeek, HW⟩
  iunfold isTLogs at Hts
  icases Hts with ⟨%t, %γa, #Hin, #Ht, #Htr, #Hsync, %Wi, %Aw, %Cw, #Hlog, -, #Hlaw, #Hcm⟩
  ihave #Htr' := Htr
  iunfold isTracer at Htr'
  icases Htr' with ⟨%sk, %ch, %rm, %fm, #Hsk, #Hsink, -, -, -, -, -, -⟩
  iunfold isLogStore at Hlog
  icases Hlog with ⟨#HLast, #HFirst, -, -, -, #HDel, -⟩
  ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft $$ []
  · iPkgInit
  wp_auto
  ihave #Hdf : (⌜false = true⌝ -∗ attDone t tc γa) $$ []
  · iapply attDone_false
  wp_apply wp_raftOrNil t tc γa false $$ [$Htr $Hdf] as %r0 -
  iunfold logDelLaw at Hlaw
  ihave ⟨%P, Hsy, Hrep⟩ := Hlaw $$ %main %(decide (r0 = null)) %mn %mx HW
  wp_apply wp_beforeWrite t tc γa _ P $$ [$Htr $Hsy] as HP
  try wp_auto
  -- the store's first index
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply HFirst $$ Htok
  iintro %first Htok
  wp_auto
  wp_apply wp_evLogDelete mn mx first as %p Hp
  wp_apply wp_raftOrNil t tc γa false $$ [$Htr $Hdf] as %r #Hr
  -- raft attached and the end of the log deleted: its commit index
  wp_join iprop(∃ c : Option w64, rtok tid ∗ EtcdGrove.HraftTrace.eventOwn p (delEvV mn mx first c) ∗
      (∀ c0 : w64, ⌜c = some c0⌝ -∗ github_com.hashicorp.raft.cidxProv tc.γ tc.rc tc.i (uint.nat c0)) ∗
      s_ptr ↦ s ∗ max_ptr ↦ mx ∗ ev_ptr ↦ p ∗ r_ptr ↦ r)
    with [Htok Hp s max ev r] as ⟨%c, Htok, Hp, #Hc, s, max, ev, r⟩
  · -- not attached (`NewRaft`'s own writes): no commit index
    iexists none
    rw [show delEvV mn mx first none = evLogDeleteV mn mx first from rfl]
    iframe Htok Hp s max ev r
    iintro %c0 %h
    cases h
  · icases Hr with (%Hrn | ⟨%hrn, %nm, #Hraft, -⟩)
    · exact absurd Hrn Hif
    wp_bind (App (Val #(methods _ _ _)) _)
    iapply HLast $$ Htok
    iapply logPeek_read own _ $$ Hpeek
    iintro %A Htok
    wp_auto
    wp_if_destruct
    · -- the end of the log deleted: `FCommit`, raft's commit index
      iunfold EtcdGrove.HraftTrace.eventOwn at Hp
      iunfold EtcdGrove.HraftTrace.eventAt at Hp
      icases Hp with ⟨%g, Hpg, %Hrel, #Hlog, #Hreq⟩
      wp_auto
      imod (monoNatLbOwn_0 (GF := GF) tc.rc.dur.ci) with #H0
      wp_apply wp_CommitIndex r tc.γ { tc.rc with names := nm } tc.i 0 $$ [$Hraft $H0] as %cv ⟨#Hcv, -⟩
      try wp_auto
      wp_join_done
      iexists (some cv)
      iframe Htok s max ev r
      isplitl [Hpg]
      · iunfold EtcdGrove.HraftTrace.eventOwn
        iunfold EtcdGrove.HraftTrace.eventAt
        iexists _
        iframe Hpg
        dsimp only [delEvV]
        iframe Hlog Hreq
        ipureintro; exact eventRel_commit g _ cv Hrel
      iintro %c0 %h
      simp only [Option.some.injEq] at h
      subst h
      iapply cidxProv_names $$ Hcv
    · wp_join_done
      iexists none
      rw [show delEvV mn mx first none = evLogDeleteV mn mx first from rfl]
      iframe Htok Hp s max ev r
      iintro %c0 %h
      cases h
  -- the report, which arms the delete; the delete; the report's end
  wp_apply wp_Begin sk tc.sc p (delEvV mn mx first c)
      (fun r => iprop(Wi (.del main (uint.nat mn) (uint.nat mx)) ∗ Aw (.del main (uint.nat mn) (uint.nat mx)) ∗
        (Cw (.del main (uint.nat mn) (uint.nat mx)) ={⊤}=∗ tc.sc.R r)))
      $$ [$Hsink $Hp HP Hrep] as ⟨%r', Hheld, -, HW, HAr, HCl⟩
  · iintro %r
    iapply Hrep $$ HP %first %c %r Hc
  try wp_auto
  wp_bind (App (App (Val #(methods _ _ _)) _) _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = #interface.nil⌝ ∗ Cw (.del main (uint.nat mn) (uint.nat mx)) ∗
      Φ #interface.nil))) $$ [Htok HW HAr HΦ]
  · iapply HDel $$ %main %mn %mx %_ %Hmx HW
    iintro HW
    iapply ncfupd_wand
    isplitl [HΦ HW HAr]
    · iunfold commitLaw at Hcm
      ihave Hc := Hcm $$ %(LogOp.del main (uint.nat mn) (uint.nat mx))
      iapply ncau_commit_del own (uint.nat mn) (uint.nat mx) (Wi (.del main (uint.nat mn) (uint.nat mx))) (Wl (.del main (uint.nat mn) (uint.nat mx))) (Aw (.del main (uint.nat mn) (uint.nat mx))) (Ar (.del main (uint.nat mn) (uint.nat mx)))
        (Cl (.del main (uint.nat mn) (uint.nat mx))) (Cw (.del main (uint.nat mn) (uint.nat mx))) iprop(rtok tid -∗ Φ #interface.nil) $$ Hc HW HAr HΦ
    iintro H
    inext
    icases H with ⟨%A, Ho, Hc⟩
    iexists A
    iframe Ho
    iintro %hi' Ho
    imod Hc $$ %hi' Ho with ⟨HCl, HK⟩
    imodintro
    isplitr; · ipureintro; rfl
    iframe HCl
    iapply HK $$ Htok
  iintro %v ⟨%Hv, HCl', HΦ⟩
  subst Hv
  imod HCl $$ HCl' with HR
  try wp_auto
  wp_apply wp_End sk tc.sc r' $$ [$Hsink $Hheld $HR]
  try wp_auto
  iexact HΦ

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
