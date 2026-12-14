/- I-W, I-R, I-CU. Read the post-catch-up record and project the pending state. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartCatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.CatchUpC12

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 620000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

open Perennial.EtcdGrove.Robust (walAbsOfHist)
variable (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)

/-- I-W. The positive committed boot prefix rules out an empty read,
so C12's bound applies to the actual final record. -/
private theorem rows_bounds (w : WalAbs) (id cid j : w64) (hm : walMetaAt w id cid)
    (hcu : catchUpCommitGe w (uint.nat j)) (hpos : 0 < (walLastRead w).commit) :
    (walLastRead w).b ≤ uint.nat j ∧ uint.nat j ≤ (walLastRead w).commit := by
  obtain ⟨H, rfl⟩ := hm
  cases he : H.getLast? with
  | none =>
    change 0 < (H.getLast?.getD walFresh).commit at hpos
    rw [he] at hpos
    exact False.elim (Nat.lt_irrefl 0 hpos)
  | some σ =>
    rw [walLastRead_made he]
    exact hcu _ H _ σ rfl he

/-- I-R. Index zero is the empty base of the full raft log. -/
private theorem rows_base_zero {S : RaftState} {σ : StorContents} {fp : List EntryM}
    (hf : FullOk S.base fp) (hs : StorageHoldsHF S σ) (h0 : σ.b = 0) : σ.base.term' = W64 0 := by
  obtain ⟨hle, ht, -⟩ := hs
  obtain ⟨hlen, -, hlast⟩ := hf
  have hσ : uint.Z σ.base.index' = 0 := by unfold StorContents.b at h0; word
  have hS : uint.Z S.base.index' = 0 := by have := uint_Z_nonneg S.base.index'; omega
  have hfp : fp = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hfp
  simp only [plogLast, List.getLast?_nil] at hlast
  unfold plogTermAt at ht
  rw [hσ, hS] at ht
  simp at ht
  rw [← ht, ← hlast]; rfl

/-- I-W, I-R. Project the log once, then restore the exact owner
and snapshot receipt that the running handoff consumes. -/
private theorem rows_pending (γw γf : GName) (h : WalH etcdDistGF) (σ : StorContents)
    (T : RaftState) (E : CoPset) (hW : ↑walStoreRN ⊆ E) (hE : ↑srvClusterN ⊆ E)
    (hb : 0 < c.γ.cl.bootLen) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    letI := srvStor (GF := etcdDistGF) c.γ
    seamPending c d bl i L γw γf h σ T ∗ notCrashed (hC := L.goose_crashGS) ∗ £ 1 ∗
      isCluster c.γ.cl srvClusterN ⊢ |={E}=> notCrashed (hC := L.goose_crashGS) ∗
        seamPending c d bl i L γw γf h σ T ∗ seamLog c L T ∗
        (∃ tc : w64, committedAtTerm c.γ.cl srvClusterN σ.hs.Term' tc ∗ ⌜σ.commit ≤ uint.nat tc⌝) ∗
        ⌜(σ.b = 0 → σ.base.term' = W64 0) ∧ (0 < σ.commit → σ.hs.Term' ≠ W64 0)⌝ := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) c.γ
  iintro ⟨Hp, Hnc, Hlc, #Hcl⟩
  iunfold seamPending at Hp
  icases Hp with ⟨%Hs, %S, %γs, %w, #Hi, #Hr, Hg, Hsd, Hbind, Ha, Hinv, Hw, Hpin, He, #Himg, Hstart, Hfull⟩
  letI : Persistent (seamStart c L S T) := by unfold seamStart; infer_instance
  ihave #Hst := Hstart
  imod seamLog_pending c d i L γw _ _ Hs S T hb E hE hW $$ [$Hi $Hr $Ha $Hnc $Hlc $Hcl $Hst]
    with ⟨Hnc, Ha, Hlog, %ht⟩
  imodintro
  iframe Hnc
  isplitr [Hlog]
  · iunfold seamPending
    iexists Hs, S, γs, w
    iframe Hi Hr Hg Hsd Hbind Ha Hinv Hw Hpin He Himg Hst Hfull
  iunfold seamLog at Hlog
  icases Hlog with ⟨#Hcat, %fp, %hf, Ho, Hlb⟩
  iunfold wal.crashImageR at Himg
  icases Himg with ⟨%hs, -⟩
  obtain ⟨-, -, -, hterm, -, -, hle, -⟩ := hs.1
  isplitl [Ho Hlb]
  · iunfold seamLog
    iframe Hcat
    iexists fp
    iframe Ho Hlb
    ipureintro; exact hf
  isplitr
  · iexists T.commit
    rw [hterm]
    iframe Hcat
    ipureintro; exact hle
  ipureintro
  refine ⟨rows_base_zero hf.1 hs.1, ?_⟩
  intro hpos
  have ht' := ht (by word)
  rw [hterm]
  intro hz; rw [hz] at ht'; revert ht'; word

/-- I-W, I-R, I-CU. The concrete successful read at the member. -/
theorem restart_rows (hb : 0 < c.γ.cl.bootLen) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    walR.rows.law (seamWI c d bl i L cfg)
      (catchUpRecord (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)))
      (fun w j => catchUpCommitGe w (uint.nat j) ∧ c.γ.cl.bootLen ≤ (walLastRead w).commit)
      cfg (memberIdD d i) c.γ.cl := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := srvStor (GF := etcdDistGF) c.γ
  intro E γw v w S j cid hW hE hcu
  obtain ⟨hcu, hboot⟩ := hcu
  iintro ⟨Ho, Hm, %hm, Hnc, Hlc, Hcl⟩
  have hp := Nat.lt_of_lt_of_le hb hboot
  obtain ⟨hbase, hcommit⟩ := rows_bounds w _ _ j hm hcu hp
  icases seam_rows_owner c d bl i L cfg γw v w S cid hm $$ [$Ho $Hm] with
    ⟨%h, %Hs, %γf, %T, Hok, Harea, Hrec, %hread, Hpend, Hkeep⟩
  imod rows_pending c d bl i L γw γf h (walLastRead w) T E hW hE hb $$ [$Hpend $Hnc $Hlc $Hcl] with
    ⟨Hnc, Hpend, Hlog, ⟨%tc, #Htc, %hct⟩, %hf⟩
  imodintro
  iframe Hnc
  iexists h, walLastRead w, Hs, cid
  iframe Hok Harea Hrec
  isplitr
  · ipureintro; exact ⟨hread.2.2, hf.1, hbase, hcommit, Or.inr (hf.2 hp), hboot⟩
  isplitl [Hpend Hlog Hkeep]
  · simp only [seamWI]
    iexists T, γf
    iframe Hpend Hlog Hkeep
    ipureintro; exact ⟨hread.1, hread.2.1, hcommit, hb⟩
  iunfold srvRtCert
  iexists tc
  iframe Htc
  ipureintro; word

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
