/- I-W, I-CU. C12 sync at the WAL owner and the call sites at the actual member. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartCatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOwnerCuts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.CatchUpC12
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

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

/-- I-W. Request the whole history when Save returned a length bound. In the
already synchronized case the handle's bound at zero suffices. -/
private theorem sync_handle (h : WalH etcdDistGF) (H : WalHist) (m : Nat) (hm : m ≤ H.length) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    letI := h.W
    {{ storage.walOpen h 1 ∗ WalFs.walSyncedLb h.dir h.γ.inc m ∗
        (⌜m < H.length⌝ → WalFs.walLenLb h.w h.dir h.γ.inc H.length) }}
      (App (Val (h.w @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"Sync")) (Val #()))
    {{ RET #(GoInterface.nil); storage.walOpen h 1 ∗ WalFs.walSyncedLb h.dir h.γ.inc H.length }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W; letI := h.inj; letI := h.sat
  iintro %Φ ⟨Hop, #Hsy, Hlen⟩ HΦ
  iunfold storage.walOpen at Hop
  icases Hop with ⟨Hop, #Hok, #H0⟩
  let n := if m < H.length then H.length else 0
  ihave #Hn : WalFs.walLenLb h.w h.dir h.γ.inc n $$ [Hlen]
  · unfold n
    split
    · iapply Hlen; ipureintro; assumption
    · iexact H0
  wp_apply (walfs.go_etcd_io.etcd.server.v3.storage.wal.WAL.wp_Sync (Sio := h.Sio)
      walSrvP walSrvMr h.R h.jr h.r h.w h.dir h.γ 1 n) $$ [Hop]
    as %err Hpost
  · iframe Hok Hop Hn
    ipureintro; exact Or.inl h.cov
  icases Hpost with (⟨%he, Hop, #Hsyn⟩ | ⟨%he, -⟩)
  · subst err
    iapply HΦ
    isplitl [Hop]
    · iunfold storage.walOpen; iframe Hop Hok H0
    by_cases hlt : m < H.length
    · have hn : n = H.length := ite_eq_left hlt
      rw [← hn]; iexact Hsyn
    · rw [show H.length = m from by omega]
      iexact Hsy
  · exfalso; exact he.2 h.cov

/-- I-W, I-CU. Sync advances the WAL owner and the normalized mark together.
The current read and all code-side names are unchanged. -/
theorem restart_sync :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    cu.sync.law (hG := ⟨G, atCtx L⟩) (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)) := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw wl w S σ
  iintro %Φ ⟨#Hpkg, Hc⟩ HΦ
  isimp only [catchUpStore, seamCatch] at Hc
  icases Hc with ⟨%a, %sd, %sloc, %Hs, -, -, Hp, Ho, -⟩
  iunfold seamOpen at Ho
  icases Ho with ⟨%h, %H, %m, %hwl, Hown, Hop, Hpur, Hlen⟩
  have hw : h.w = wl := hwl.1
  subst wl
  iunfold seamOwner at Hown
  icases Hown with ⟨%γf, %γs, %g, %γb, %xc, %Hs0, %q, %hf, #Hi, #Hhist, #Hgs, #Hsd, #Hbind,
    #Hinv, #Hlb, Hw, Hpin, #Hkeep, Harea, #Hsy, Hstart⟩
  obtain ⟨hdir, hm, hread, rfl, hlast, _⟩ := hf
  letI : ∀ x, Timeless (bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf x) := by
    intro x; unfold bkImage.srvSnapSd snapSaved; infer_instance
  iapply wp_ncfupd_post _ _ rfl
  wp_apply (sync_handle L h H m hm) $$ [Hop Hlen] as ⟨Hop, #Hsync⟩
  · iframe Hop Hlen Hsy
  iintro Hnc
  have hh : (↑walHistKN : CoPset) ⊆ ⊤ ∖ ↑walStoreRN := by
    have hd : (↑walHistKN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => hd p ⟨hp, hn⟩⟩
  imod storeR_sync ⊤ CoPset.subseteq_top hh h γs γw c.γ.cl (memberIdD d i)
    (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) H m
    $$ Hi Hgs Hinv Hlb Hsync Hnc Hp Hpin Hw with ⟨Hnc, Hp, Hpin, Hw⟩
  imodintro
  iframe Hnc
  iapply HΦ
  isplitr
  · ipureintro; rfl
  iexists (walAbsOfHist h.md H H.length)
  isplitl
  · iapply seam_open_wrap c d bl i L cfg γw h.w (walAbsOfHist h.md H H.length) S σ
    iframe Hp
    iunfold seamOpen
    iexists h, H, H.length
    iframe Hop Hpur
    isplitr
    · ipureintro; exact hwl
    isplitl
    · iunfold seamOwner
      iexists γf, γs, g, γb, xc, Hs0, q
      iframe Hi Hhist Hgs Hsd Hbind Hinv Hlb Hw Hpin Hkeep Harea Hsync Hstart
      ipureintro; exact ⟨hdir, Nat.le_refl _, hread, rfl, hlast, by omega⟩
    iintro %hbad
    exact False.elim ((Nat.lt_irrefl _) hbad)
  ipureintro
  intro md H' k he
  unfold walAbsOfHist at he ⊢
  cases he
  simp only [List.take_length, Robust.walReadsOf_length]

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
