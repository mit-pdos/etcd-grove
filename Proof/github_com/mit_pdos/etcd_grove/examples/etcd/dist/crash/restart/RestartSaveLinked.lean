/- I-CU, I-W. Both catch-up saves preserve the installed history owner. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartCallbacks
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestartWriteLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartCatchLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalOwnerCuts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.CatchUpC12
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1250000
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


open Perennial.EtcdGrove.Robust (SDK walReadsOf walNz)

/-- I-W. The unchanged raw cursor still indicates the same normalized
mark on the extended history. The last operation actually wrote. -/
private theorem append_cursor (md : Robust.WalMeta) (Hl H : WalHist) (n : Nat)
    (o : WalOp) (hn : n ≤ Hl.length) (hp : Hl <+: H) (hw : Robust.walWrites o = true) :
    WalAbs.made md (walReadsOf (H ++ [o])) (walNz (Hl.take n)).length =
        walAbsOfHist md (H ++ [o]) n ∧
    n ≤ (H ++ [o]).length ∧ (walNz ((H ++ [o]).take n)).length < (walNz (H ++ [o])).length := by
  obtain ⟨A, rfl⟩ := hp
  have hle : n ≤ (Hl ++ A).length := by simp; omega
  have hlt := (Robust.walNz_prefix (List.take_prefix n (Hl ++ A))).length_le
  rw [List.take_append_of_le_length hn] at hlt
  simp only [walAbsOfHist, List.take_append_of_le_length hle, List.take_append_of_le_length hn]
  refine ⟨trivial, by simp; omega, ?_⟩
  rw [Robust.walNz_append (Hl ++ A) [o], List.length_append]
  have ho : walNz [o] = [o] := by simp [walNz, hw]
  rw [ho, List.length_singleton]
  omega

/-- I-CU. A plain raise and a deciding Save differ only in the read
callback. In both cases the hard state writes and the mark stays put. -/
private theorem restart_save (γw γf : GName) (wl p : Loc) (w : WalAbs) (S : RaftState)
    (σ σ' : StorContents) (st : HardStateM) (tail : Option SnapshotMetadataM)
    (hrise : σ.commit < uint.nat st.Commit')
    (hmode : match tail with
      | none => σ' = { σ with hs := st }
      | some sm => st.Commit' = sm.Index' ∧ σ' = ⟨st, some (SnapshotM.mk [] sm), entryID.mk sm.Term' sm.Index', []⟩) :
    letI : GooseLocalGS etcdDistGF := atCtx L
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    {{ allocPendR γw (1 : Qp).half ∗ seamOpen c d bl i L cfg γw wl w S σ tail ∗
       walHsIn p st ∗ Robust.bootFixOf c.γ.cl S σ' ∗ (∃ g, sdAtR γw g γf) ∗
       walReadOk c.γ.cl (fun j => SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (uint.nat j)) σ' }}
      (App (App (Val (wl @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.wal.WAL.ty @!! go!"Save"))
        (Val #p)) (Val #(slice.nil)))
    {{ RET #(GoInterface.nil); ∃ w' : WalAbs,
       (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)).WOw γw wl w' S σ' ∗
         ⌜∀ md H m, w = .made md H m → w' = .made md (H ++ [σ']) m⌝ }} := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro %Φ ⟨Hp, Ho, #Hhs, #Hbf, ⟨%g', #Hsd'⟩, #Hrok⟩ HΦ
  iunfold seamOpen at Ho
  icases Ho with ⟨%h, %Hl, %n, %hwl, Hown, Hop, Hpur, -⟩
  have hw : h.w = wl := hwl.1
  subst wl
  iunfold seamOwner at Hown
  icases Hown with ⟨%γf', %γs, %g, %γb, %xc, %Hs0, %q, %hf, #Hi, #Hhist, #Hgs, #Hsd, #Hbind,
    #Hinv, #Hlb, Hw, Hpin, #Hkeep, Harea, #Hsy, -⟩
  ihave %hfg := sdAtR_agree γw g γf' g' γf $$ Hsd Hsd'
  have hγ := hfg.2
  subst γf'
  obtain ⟨hdir, hn, hread, rfl, _, _⟩ := hf
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  letI : ∀ x, Timeless (sd x) := by intro x; unfold sd bkImage.srvSnapSd snapSaved; infer_instance
  have hpos : 0 < uint.nat st.Commit' := by omega
  ihave Hstep := c12_cert_save c.γ.cl S sd h.md Hs0 Hl st σ' hpos (by
    intro hmo
    cases tail with
    | none =>
      simp only at hmode
      subst σ'
      exact c12_raise _ _ _ _ _ _ _ hread (c12_clean (List.prefix_refl _) hwl.2 hmo) hrise
    | some sm =>
      obtain ⟨hcommit, rfl⟩ := hmode
      obtain ⟨A, al, rfl, hA, hnd, -⟩ := hwl.2
      rw [hcommit] at hrise
      exact c12_saveSnap _ _ _ _ A σ sm al st hA hnd hrise hcommit) $$ [Hbf Hrok]
  · iframe Hbf Hrok
  let Q := fun H : WalHist => (iprop(⌜Hl <+: H ∧ walRead (H ++ [WalOpG.save st ([] : List EntryM)]) = some σ' ∧
    walNeedsDrop (H ++ [WalOpG.save st ([] : List EntryM)]) = false ∧ walReadsOf (H ++ [WalOpG.save st ([] : List EntryM)]) = walReadsOf Hl ++ [σ']⌝) : IProp etcdDistGF)
  have hoc : ⊢ walOpCert (GF := etcdDistGF) c.γ.cl sd (.save st []) := by
    iunfold walOpCert; ipureintro; trivial
  ihave #Hoc := hoc
  ihave Hau := storeR_appendAU h γs γw c.γ.cl (memberIdD d i) sd S Hs0 Hl n (.save st []) Q $$
    Hi Hgs Hhist Hinv Hlb Hp Hpin Hw Hoc Hstep
  iapply (write_save h p st (fun H : WalHist => iprop(allocPendR γw (1 : Qp).half ∗
    ghostVar (WalU.auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
    walAbsU γw (1 : Qp).half (.made h.md (walReadsOf (H ++ [WalOpG.save st ([] : List EntryM)])) (walNz (Hl.take n)).length) ∗
    walHistShLbK γs (H ++ [WalOpG.save st ([] : List EntryM)]) ∗ walHistLb h (H ++ [WalOpG.save st ([] : List EntryM)]) ∗ Q H)))
    $$ %Φ [Hop Hau]
  · iframe Hop Hhs Hau
  inext
  iintro ⟨Hop, %H, ⟨Hp, Hpin, Hw, #Hlb', -, %hr⟩, #Hlen⟩
  obtain ⟨hpre, hr, hd, hrows⟩ := hr
  have hwrite : Robust.walWrites (.save st []) = true := by
    simp [Robust.walWrites]
    exact Or.inr (Or.inr (fun hz => by rw [hz] at hpos; simp at hpos))
  obtain ⟨he, hle, hlt⟩ := append_cursor h.md Hl H n (.save st []) hn hpre hwrite
  isimp only [he] at Hw
  have hnz : walNz (H ++ [WalOpG.save st ([] : List EntryM)]) ≠ [] := List.length_pos_iff.mp (by omega)
  have hlast : σ' = walLastRead (walAbsOfHist h.md (H ++ [WalOpG.save st ([] : List EntryM)]) n) := by
    rw [walLastRead, Robust.walAbsOfHist_contents _ _ hnz hr]; rfl
  iapply HΦ
  iexists walAbsOfHist h.md (H ++ [WalOpG.save st ([] : List EntryM)]) n
  isplitl
  · iapply seam_open_wrap c d bl i L cfg
    iframe Hp
    iunfold seamOpen
    iexists h, (H ++ [WalOpG.save st []]), n
    iframe Hop Hpur
    isplitr
    · ipureintro; exact ⟨rfl, hd⟩
    isplitl
    · iunfold seamOwner
      iexists γf, γs, g, γb, xc, Hs0, q
      iframe Hi Hhist Hgs Hsd Hbind Hinv Hlb' Hw Hpin Hkeep Harea Hsy
      isplitr
      · ipureintro; exact ⟨hdir, hle, hr, rfl, hlast, fun _ => hlt⟩
      iunfold Robust.bootFixOf at Hbf
      icases Hbf with ⟨%l, %ci, %e, %rt, %k, %hf, #Hl, #Hc, #Himg⟩
      iexists raftBootFix S ci e.term rt
      iframe Himg
      iunfold seamStart; iright
      iexists l, ci, e, rt, k
      iframe Hl Hc
      ipureintro; exact ⟨hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2, rfl⟩
    iintro %_
    rw [List.length_append, List.length_singleton]; iexact Hlen
  ipureintro
  intro md H' m he'
  unfold walAbsOfHist at he'
  cases he'
  rw [← he, hrows]

/-- I-CU. Raise a commit within the existing log using the clean owner. -/
theorem restart_saveRaise (a : Inputs) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    cu.saveRaise.law (hG := ⟨G, atCtx L⟩) (member c d bl i a) (seamWI c d bl i L cfg)
      (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)) c.γ.cl := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γd γf wl w S σ p st hr
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, realSD, seamWI]
  iintro %Φ ⟨-, Hopen, #Hhs, Hbf, ⟨Hsd, -⟩, Hr⟩ HΦ
  isimp only [catchUpStore, seamCatch] at Hopen
  icases Hopen with ⟨%a', %sd, %sloc, %Hs, -, -, Hp, Ho, -⟩
  wp_apply (restart_save c d bl i L cfg γw γf wl p w S σ { σ with hs := st } st none hr rfl)
    $$ [Hp Ho Hbf Hsd Hr] as Hpost
  · iframe Hp Ho Hhs Hbf Hsd Hr
  iapply HΦ
  iframe Hhs
  isplitr
  · ipureintro; rfl
  iExactEq Hpost; rfl

/-- I-CU. The pending snapshot is the sole newly committed snapshot. -/
theorem restart_saveSnap (a : Inputs) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    cu.saveSnap.law (hG := ⟨G, atCtx L⟩) (member c d bl i a) (seamWI c d bl i L cfg)
      (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)) c.γ.cl := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γd γf wl w S σ p st sm hr hs σ'
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, realSD, seamWI]
  iintro %Φ ⟨-, Hopen, #Hhs, Hbf, ⟨Hsd, -⟩, Hr⟩ HΦ
  isimp only [catchUpStore, seamCatch] at Hopen
  icases Hopen with ⟨Hp, Ho⟩
  wp_apply (restart_save c d bl i L cfg γw γf wl p w S σ σ' st (some sm)
    (by rw [hs]; exact hr) ⟨hs, rfl⟩) $$ [Hp Ho Hbf Hsd Hr] as Hpost
  · iframe Hp Ho Hhs Hbf Hsd Hr
  iapply HΦ
  iframe Hhs
  isplitr
  · ipureintro; rfl
  iExactEq Hpost; rfl

/-- I-CU. SaveSnapshot appends a record above the old commit and
synchronizes it. The pending handle keeps the preceding clean read. -/
theorem restart_snap (a : Inputs) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    cu.snap.law (hG := ⟨G, atCtx L⟩) (member c d bl i a) (seamWI c d bl i L cfg)
      (catchUpStore (seamCatch c d bl i L cfg) c.γ.cl (memberIdD d i)) c.γ.cl := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γd' γf' wl w S σ sp pc sm hrise hroom hsize
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, realSD, seamWI]
  iintro %Φ ⟨-, Hc, Hsp, #Hsv, ⟨⟨%gd, #HsdL⟩, -⟩, #HSD⟩ HΦ
  isimp only [catchUpStore, seamCatch] at Hc
  icases Hc with ⟨%a, %sd0, %sloc0, %Hs, -, -, Hp, Ho, -⟩
  iunfold seamOpen at Ho
  icases Ho with ⟨%h, %Hl, %n, %hwl, Hown, Hop, Hpur, -⟩
  have hw : h.w = wl := hwl.1
  subst wl
  iunfold seamOwner at Hown
  icases Hown with ⟨%γf, %γs, %g, %γb, %xc, %Hs0, %q, %hf, #Hi, #Hhist, #Hgs, #Hsd, #Hbind,
    #Hinv, #Hlb, Hw, Hpin, #Hkeep, Harea, -, Hstart⟩
  obtain ⟨hdir, hn, hread, rfl, _, _⟩ := hf
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  letI : ∀ x, Timeless (sd x) := by intro x; unfold sd bkImage.srvSnapSd snapSaved; infer_instance
  let Q := fun H : WalHist => (iprop(⌜Hl <+: H ∧ walRead H = some σ ∧ walNoDangling H ∧
    walReadsOf (H ++ [WalOpG.snap sm false]) = walReadsOf Hl ++ [σ]⌝) : IProp etcdDistGF)
  ihave Hstep := c12_cert_snap c.γ.cl S sd h.md Hs0 Hl σ sm hread hwl.2 hrise hroom
  -- (WAL lead 22, O) the record's certificate, from `cu.snap.law`'s carried facts: the law's names agree with the
  -- owner's on `γf`, `R.SD` is `SDK` of the member's hook there, and the index is above the old commit, so positive
  ihave %hfg := sdAtR_agree γw g γf gd γf' $$ Hsd HsdL
  obtain ⟨-, hγf⟩ := hfg
  subst hγf
  ihave #Hoc : walOpCert c.γ.cl sd (.snap sm false) $$ []
  · iunfold walOpCert
    isplitr
    · iexact Hsv
    iapply SDK_pos sd sm.Index' (by omega) $$ HSD
  ihave Hau := storeR_appendAU h γs γw c.γ.cl (memberIdD d i) sd S Hs0 Hl n (.snap sm false) Q $$
    Hi Hgs Hhist Hinv Hlb Hp Hpin Hw Hoc Hstep
  iapply wp_ncfupd_post _ _ rfl
  wp_apply (write_snap h sp pc sm hsize hroom (fun H : WalHist => iprop(allocPendR γw (1 : Qp).half ∗
    ghostVar (WalU.auxOf γw).2.1 (1 : Qp).half ((h.γ.inc, some (h.γ.inc, h.γh, h.md)) : PinR) ∗
    walAbsU γw (1 : Qp).half (.made h.md (walReadsOf (H ++ [WalOpG.snap sm false])) (walNz (Hl.take n)).length) ∗
    walHistShLbK γs (H ++ [WalOpG.snap sm false]) ∗ walHistLb h (H ++ [WalOpG.snap sm false]) ∗ Q H)))
    $$ [Hop Hsp Hau] as ⟨Hop, Hsp, %H, ⟨Hp, Hpin, Hw, #Hlb', -, %hr⟩, #Hsync⟩
  · iframe Hop Hsp Hau
  iintro Hnc
  obtain ⟨hpre, hr, hnd, hrows⟩ := hr
  obtain ⟨he, hle, hlt⟩ := append_cursor h.md Hl H n (.snap sm false) hn hpre rfl
  isimp only [he] at Hw
  let B := H ++ [WalOpG.snap sm false]
  have hs : σ.hs = walLastHS H := walReadCut_hs (k := 0) (by rw [walReadCut_zero]; exact hr)
  have hr' : walRead B = some σ := (walRead_snoc_snap_above H sm false (by rw [← hs]; exact hrise)).trans hr
  have hnz : walNz B ≠ [] := Robust.walNz_ne_nil_of_snap (m := sm) (al := false) (by simp [B])
  have hlast : σ = walLastRead (walAbsOfHist h.md B B.length) := by
    rw [walLastRead, Robust.walAbsOfHist_contents _ _ hnz hr']; rfl
  have hh : (↑walHistKN : CoPset) ⊆ ⊤ ∖ ↑walStoreRN := by
    have hd : (↑walHistKN : CoPset) ## ↑walStoreRN := ndot_ne_disjoint nroot (by decide)
    exact fun p hp => Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => hd p ⟨hp, hn⟩⟩
  have hlen : B.length = H.length + 1 := by simp [B]
  isimp only [← hlen] at Hsync
  imod storeR_sync ⊤ CoPset.subseteq_top hh h γs γw c.γ.cl (memberIdD d i) sd B n
    $$ Hi Hgs Hinv Hlb' Hsync Hnc Hp Hpin Hw with ⟨Hnc, Hp, Hpin, Hw⟩
  imodintro
  iframe Hnc
  iapply HΦ
  iframe Hsp
  isplitr
  · ipureintro; rfl
  iexists (walAbsOfHist h.md B B.length)
  isplitl
  · isimp only [catchUpStore, seamCatch]
    iframe Hp
    iunfold seamOpen
    iexists h, B, B.length
    iframe Hop Hpur
    isplitr
    · ipureintro; exact ⟨rfl, H, false, rfl, hr, hnd, rfl⟩
    isplitl
    · iunfold seamOwner
      iexists γf, γs, g, γb, xc, Hs0, q
      iframe Hi Hhist Hgs Hsd Hbind Hinv Hlb' Hw Hpin Hkeep Harea Hsync Hstart
      ipureintro; exact ⟨hdir, Nat.le_refl _, hr', rfl, hlast, by omega⟩
    iintro %hbad
    exact False.elim ((Nat.lt_irrefl _) hbad)
  ipureintro
  intro md H' m he'
  unfold walAbsOfHist at he' ⊢
  cases he'
  change walReadsOf B = walReadsOf Hl ++ [σ] at hrows
  rw [List.take_length, hrows, ← hrows, Robust.walReadsOf_length]

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
