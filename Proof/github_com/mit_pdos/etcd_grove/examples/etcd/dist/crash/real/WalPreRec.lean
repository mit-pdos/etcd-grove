/- Lean-first (no Rocq counterpart).

**The cross-generation record of a WAL area** (I-W; WI-2 (c), ported from WAL lead 7's scratch v2, #92 7673834306 /
7673914512; rulings 1-4 of 7673712634). A WAL area's generation names, for its directory, the pre-crash history `H0`
its old tail may hold past its own (`walPreH`); the record `walPreRecR a cl QF Hc` says every such history is
certified as raft's owner held it at the crash of the generation that wrote it (`walPreCertsAt`: scan certificates from
a base `n`, `(walSrvHist H0).take n` a prefix of the at-rest history `Hc`), its certificates converted to the member's
cross-generation form `QF γf` at that generation's floor name `γf`.

- `walPreCertsR_nil`, `walPreCertsR_mono`, `walPreRecR_mono`: the empty history; the record is upward closed in `Hc`.
- `walHistH_preCrash`: `walPreH_crash` inside `walHistH`.
- `walU_lentImg_restP`, `walKeep_crashK_imgP`: the post-handoff crash keeping the record (`walKeep_crashK_img` at
  `RestW := walRestWR`, the at-rest WAL with its record), additive beside `real/WalKeepImg.lean`'s.
- `tornScanRP`, `tornScanRP_cert`: the torn scan with codex-1's pinned row (`tornRowPin`, #92 7673269864) and the
  record, certified through the named interface `tornPreCert.law` (MOVED; producer: the pure torn lemma).
- (WAL lead 18) `walDangQF`/`walHistCertsKQ`: the carry of a base's dangling records in the member's form, with its two
  producers (`walHistCertsKQ_of_K` after the handoff, `walHistCertsKQ_atEnd` before it) and its consumer
  (`walHistCertsKQ_dang_sdk`: a record a torn `Save` revives); `scan_valid_le`, `pin_interval_B'`, `tornSnap_sdk_B'`:
  codex-1's pinned-prefix lemmas under B' (a valid scan snapshot is at or below `H0`'s last commit, so not in the suffix).

(WAL lead 25) `walPreCertsR`/`walDangR` quantify over the local part only (the global part is the ambient one), so
records of different generations meet in one `walHistCertsKQ` (`walDangQF_local`, `walDangR_here`, `walPreRecR_gen`).
The pre-handoff arms building the record are in `real/WalCrashW33R.lean` (`storeR_crashR`). Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepImg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepRVse
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH
import Proof.go_etcd_io.etcd.server.v3.storage.wal.SegPre

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walNz walWrites walNz_prefix WalAbs walAbsOfHist walAbsOfHist_cons walReadsOf walHistH_crashK
  walKeep_crashK raftProtoX_of_crashW SDK walLentAt)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- A snapshot record at or below the commit is in the prefix the suffix's condition leaves out. -/
theorem walSnapsAbove_inPrefix (I : WalHist) (t : Nat) (c : w64) (h : walSnapsAbove (I.drop t) c)
    (m : SnapshotMetadataM) (al : Bool) (hm : WalOpG.snap m al ∈ I) (hle : uint.nat m.Index' ≤ uint.nat c) :
    WalOpG.snap m al ∈ I.take t := by
  rw [← List.take_append_drop t I] at hm
  rcases List.mem_append.1 hm with h1 | h2
  · exact h1
  · exact absurd (h m al h2) (by omega)

/-- P1 (post-handoff): at the member's location, the saved file gives the member's form. -/
theorem walDangQF_of_valid (cl : Cluster) (sl : Option GName) (γd γf : GName) (hsl : sl = some γd)
    (QF : GName → w64 → IProp GF) (Hs : WalHist) :
    walDanglingValid cl sl Hs ∗ □ (∀ γd j, ⌜sl = some γd⌝ -∗ snapSaved γd j -∗ QF γf j) ⊢ walDangQF cl QF Hs := by
  iintro ⟨#Hd, #Hc⟩
  iunfold walDanglingValid at Hd
  iunfold walDangQF
  imodintro
  iintro %m %al %hm
  icases Hd $$ %m %al %hm with ⟨#Hv, #Hs⟩
  iframe Hv
  iexists γf
  ihave #Hsv := Hs $$ %γd %hsl
  imodintro
  iapply Hc $$ %γd %m.Index' %hsl Hsv

theorem walHistCertsKQ_of_K (cl : Cluster) (sl : Option GName) (γd γf : GName) (hsl : sl = some γd)
    (sd : w64 → IProp GF) (QF : GName → w64 → IProp GF) (Hs : WalHist) (n : Nat) :
    walHistCertsK cl sl sd Hs n ∗ □ (∀ γd j, ⌜sl = some γd⌝ -∗ snapSaved γd j -∗ QF γf j) ⊢
      walHistCertsKQ cl sl sd QF Hs n := by
  iintro ⟨#H, #Hc⟩
  iunfold walHistCertsK at H
  icases H with ⟨%σ0, %k, %hb, #H1, #H2, #H3, #H4, #H5⟩
  iunfold walHistCertsKQ
  iexists σ0, k
  iframe H2 H3 H4 H5
  isplitr
  · ipureintro
    exact ⟨hb.1, hb.2.1, (hb.2.2.1 _ (Nat.le_refl _)).1, hb.2.2.2.1⟩
  iapply walDangQF_of_valid cl sl γd γf hsl QF (Hs.take k)
  iframe H4 Hc

omit sem wal_sem package_sem in
/-- P2 (pre-handoff): the base at the end of the at-rest history, at no location, from the carry. -/
theorem walHistCertsKQ_atEnd (cl : Cluster) (sd : w64 → IProp GF) (QF : GName → w64 → IProp GF) (Hs : WalHist)
    (σ0 : StorContents) (hb : walRead Hs = some σ0) :
    walSnapDur sd σ0 ∗ walDangQF cl QF Hs ⊢ walHistCertsKQ cl none sd QF Hs Hs.length := by
  iintro ⟨#H2, #Hq⟩
  iunfold walHistCertsKQ
  iexists σ0, Hs.length
  rw [List.take_length, List.drop_length]
  iframe H2 Hq
  isplitr
  · ipureintro
    refine ⟨Nat.le_refl _, Nat.le_refl _, hb, ?_⟩
    intro j hj hj'
    rw [Nat.le_antisymm hj' hj, List.take_length]
    exact Nat.le_refl _
  isplitr
  · iunfold walHistCerts
    iapply BigSepL.bigSepL_nil.2; iempintro
  isplitr
  · iunfold walDanglingValid
    iunfold walDangQF at Hq
    imodintro
    iintro %m %al %hm
    icases Hq $$ %m %al %hm with ⟨#Hv, -⟩
    iframe Hv
    iintro %γd %h; cases h
  · iunfold walRecvSaved
    imodintro
    iintro %p %m %al %j %h %γd %e; cases e

theorem walDangQF_nil (cl : Cluster) (QF : GName → w64 → IProp GF) : ⊢ walDangQF cl QF [] := by
  iunfold walDangQF
  imodintro
  iintro %m %al %hm
  exact absurd hm.1 (by simp [walLive])

/-- (WAL lead 32) The scan projection of a history gives that of each prefix covering its base. -/
theorem walHistCertsKQ_take (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (QF : GName → w64 → IProp GF)
    (Hs : WalHist) (n j : Nat) (hn : n ≤ j) :
    walHistCertsKQ cl sl sd QF Hs n ⊢ walHistCertsKQ cl sl sd QF (Hs.take j) n := by
  iintro #H
  iunfold walHistCertsKQ at H
  icases H with ⟨%σ0, %k, %hb, #H2, #H3, #H4, #H5, #H6⟩
  have hk : k ≤ j := Nat.le_trans hb.1 hn
  have htk : ∀ i, i ≤ j → (Hs.take j).take i = Hs.take i := fun i hi => by
    rw [List.take_take, Nat.min_eq_left hi]
  iunfold walHistCertsKQ
  iexists σ0, k
  rw [htk k hk]
  iframe H2 H4 H6
  isplitr
  · ipureintro
    refine ⟨hb.1, by simp only [List.length_take]; omega, hb.2.2.1, ?_⟩
    intro i h1 h2
    have hi : i ≤ j := by simp only [List.length_take] at h2; omega
    have hi' : i ≤ Hs.length := by simp only [List.length_take] at h2; omega
    rw [htk i hi]
    exact hb.2.2.2 i h1 hi'
  isplitr
  · rw [List.drop_take]
    iapply walHistCerts_take $$ H3
  · iunfold walRecvSaved
    iunfold walRecvSaved at H5
    imodintro
    iintro %p %m %al %i %hp
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := hp
    have hi : i ≤ j := by simp only [List.length_take] at hp4; omega
    have hi' : i ≤ Hs.length := by simp only [List.length_take] at hp4; omega
    have hpj : p < j := by omega
    rw [htk i hi] at hp5
    rw [List.getElem?_take, if_pos hpj] at hp2
    have hh : k ≤ p ∧ Hs[p]? = some (WalOpG.snap m al) ∧ p < i ∧ i ≤ Hs.length ∧
        uint.nat (walLastHS (Hs.take i)).Commit' < uint.nat m.Index' := ⟨hp1, hp2, hp3, hi', hp5⟩
    iapply H5 $$ %p %m %al %i %hh

theorem walHistCertsKQ_nil (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (QF : GName → w64 → IProp GF)
    (n : Nat) : walHistCertsK cl sl sd [] n ⊢ walHistCertsKQ cl sl sd QF [] n := by
  iintro #H
  iunfold walHistCertsK at H
  icases H with ⟨%σ0, %k, %hb, #H1, #H2, #H3, #H4, #H5⟩
  iunfold walHistCertsKQ
  iexists σ0, k
  iframe H2 H3 H4 H5
  isplitr
  · ipureintro
    exact ⟨hb.1, hb.2.1, (hb.2.2.1 _ (Nat.le_refl _)).1, hb.2.2.2.1⟩
  rw [List.take_nil]
  iapply walDangQF_nil

/-- **The revived dangling record**: a live record of the certified prefix above its commit (a torn `Save` may raise
the scan's commit over it) has its index in the member's form: at or after the base from `walHistCerts`, before it
from the carry. -/
theorem walHistCertsKQ_dang_sdk (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF)
    (QF : GName → w64 → IProp GF) (γf : GName) (Y : WalHist) (n : Nat) (hn : n ≤ Y.length)
    (m : SnapshotMetadataM) (al : Bool)
    (hm : WalOpG.snap m al ∈ walLive (Y.take n) ∧ uint.nat (walLastHS (Y.take n)).Commit' < uint.nat m.Index') :
    walHistCertsKQ cl sl sd QF Y n ∗ □ (∀ j, sd j -∗ QF γf j) ⊢ ∃ γ, SDK (QF γ) (uint.nat m.Index') := by
  iintro ⟨#Hk, #Hconv⟩
  iunfold walHistCertsKQ at Hk
  icases Hk with ⟨%σ0, %k, %Hb, -, #Hc, -, -, #Hq⟩
  obtain ⟨hkn, hb⟩ := Hb
  have hmono := hb.2.2 n hkn hn
  obtain ⟨hmem, hlt⟩ := hm
  obtain ⟨d, hd⟩ : ∃ d, n = k + d := ⟨n - k, by omega⟩
  have hmem' : WalOpG.snap m al ∈ walLive (Y.take k ++ (Y.drop k).take d) := by
    rw [← List.take_add, ← hd]; exact hmem
  rcases walLive_snap_append_cases hmem' with h1 | h2
  · iunfold walDangQF at Hq
    icases Hq $$ %m %al [] with ⟨-, %γ, #HQ⟩
    · ipureintro; exact ⟨h1, by omega⟩
    iexists γ
    iunfold SDK; iright; iexists m.Index'
    isplitr
    · ipureintro; rfl
    iexact HQ
  · obtain ⟨i, hi0⟩ := List.mem_iff_getElem?.1 h2
    have hid : i < d := by
      have := (List.getElem?_eq_some_iff.1 hi0).1
      simp only [List.length_take] at this
      omega
    have hi : (Y.drop k)[i]? = some (WalOpG.snap m al) := by
      rw [List.getElem?_take_of_lt hid] at hi0; exact hi0
    iunfold walHistCerts at Hc
    ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ (o : WalOp) => walOpCert (GF := GF) cl sd o) hi $$ Hc
    iunfold walOpCert at Hv
    icases Hv with ⟨-, #Hd⟩
    iexists γf
    iunfold SDK; iright; iexists m.Index'
    isplitr
    · ipureintro; rfl
    imodintro; iapply Hconv $$ Hd

theorem walDangQF_local (L0 L1 : GooseLocalGS GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) :
    walDangQF (hG := ⟨hG.goose_globalGS, L0⟩) cl QF Hc ⊢ walDangQF (hG := ⟨hG.goose_globalGS, L1⟩) cl QF Hc :=
  .rfl

/-- (I-W; WAL lead 25) `walDangR` at the ambient generation. -/
theorem walDangR_here (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) :
    walDangR cl QF Hc ⊢ walDangQF cl QF Hc := by
  iunfold walDangR
  iintro ⟨%L0, #Hq⟩
  iapply walDangQF_local L0 hG.goose_localGS cl QF Hc
  iexact Hq

/-- At the member's snapshot location, its saved files converted. -/
theorem walDangR_of (cl : Cluster) (sl : Option GName) (γd γf : GName) (hsl : sl = some γd)
    (QF : GName → w64 → IProp GF) (Hc : WalHist) :
    walDanglingValid (GF := GF) cl sl Hc ∗ □ (∀ γd j, ⌜sl = some γd⌝ -∗ snapSaved γd j -∗ QF γf j) ⊢
      walDangR cl QF Hc := by
  iintro #H
  iunfold walDangR
  iexists hG.goose_localGS
  imodintro
  iapply walDangQF_of_valid cl sl γd γf hsl QF Hc
  iexact H

theorem walPreCertsR_nil (cl : Cluster) (QF : GName → w64 → IProp GF) (γf : GName) (Hc : WalHist) :
    ⊢ walPreCertsR (GF := GF) cl QF Hc [] := by
  iunfold walPreCertsR
  iexists hG.goose_localGS
  imodintro
  iunfold walPreCertsAt
  iexists γf, none, (fun _ => iprop(False)), 0, 0
  have hn : walSrvHist ([] : List (WalOpG WalEnt)) = [] := rfl
  rw [hn, List.take_zero]
  ihave #Hc := walSnapCert_fresh (GF := GF) cl
  isplitl
  · iapply walHistCertsKQ_nil
    iapply walHistCertsK_alloc cl none (fun _ => iprop(False)) [] walFresh histReads_fresh
    iframe Hc
    isplitl
    · iunfold walSnapDur; ileft; ipureintro; rfl
    · iapply walDanglingValid_nil cl none
  isplitr
  · ipureintro
    refine ⟨by simp [walCommitMono], Nat.le_refl _, Nat.le_refl _, by simp, ?_⟩
    intro m al h; simp at h
  isplitr
  · imodintro; iintro %j H; iexfalso; iexact H
  · imodintro; iintro %γd %j %h; cases h

/-- The record's base relation is upward closed in the at-rest history. -/
theorem walPreCertsR_mono (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc Hc' : WalHist) (h : Hc <+: Hc')
    (H0 : List (WalOpG WalEnt)) : walPreCertsR (GF := GF) cl QF Hc H0 ⊢ walPreCertsR cl QF Hc' H0 := by
  iunfold walPreCertsR
  iintro ⟨%L0, #Hc⟩
  iexists L0
  imodintro
  iunfold walPreCertsAt at Hc
  iunfold walPreCertsAt
  icases Hc with ⟨%γf, %sl, %sd, %n, %t, #Hk, %hp, #H1, #H2⟩
  iexists γf, sl, sd, n, t
  iframe Hk H1 H2
  ipureintro; exact ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1.trans h, hp.2.2.2.2⟩

theorem walPreRecR_mono (a : WalA GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc Hc' : WalHist)
    (h : Hc <+: Hc') : walPreRecR a cl QF Hc ⊢ walPreRecR a cl QF Hc' := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iunfold walPreRecR
  iintro #Hr
  imodintro
  iintro %H0 #Hp
  iapply walPreCertsR_mono cl QF Hc Hc' h H0
  iapply Hr $$ %H0 Hp

/-- (I-W; WAL lead 28's design, #92 7677443019 item 2) **The at-rest history's own certificate**: every pre-crash
history whose server records are the at-rest history `Hc` is certified at `Hc`. The at-rest crash's new `walPreH` may be
the files' own history (`walPreH_crash`), which the record `walPreRecR` does not cover; the crash that left the WAL at
rest holds its certificates and carries them here. Generation-free, as `walPreCertsR`. -/
def walSelfR (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) : IProp GF :=
  iprop(□ ∀ H0 : List (WalOpG WalEnt), ⌜walSrvHist H0 = Hc⌝ -∗ walPreCertsR cl QF Hc H0)

instance walSelfR_persistent (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) :
    Persistent (walSelfR cl QF Hc) := by unfold walSelfR; infer_instance

theorem walSelfR_gen (L0 L1 : GooseLocalGS GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) :
    walSelfR (hG := ⟨hG.goose_globalGS, L0⟩) cl QF Hc ⊢ walSelfR (hG := ⟨hG.goose_globalGS, L1⟩) cl QF Hc := .rfl

/-- The blank images' (and `.none`'s) self certificate, at `Hc = []`. -/
theorem walSelfR_nil (cl : Cluster) (QF : GName → w64 → IProp GF) (γf : GName) :
    ⊢ walSelfR (GF := GF) cl QF [] := by
  iunfold walSelfR
  imodintro
  iintro %H0 %he
  iunfold walPreCertsR
  iexists hG.goose_localGS
  imodintro
  iunfold walPreCertsAt
  iexists γf, none, (fun _ => iprop(False)), 0, 0
  rw [he, List.take_zero]
  ihave #Hc := walSnapCert_fresh (GF := GF) cl
  isplitl
  · iapply walHistCertsKQ_nil
    iapply walHistCertsK_alloc cl none (fun _ => iprop(False)) [] walFresh histReads_fresh
    iframe Hc
    isplitl
    · iunfold walSnapDur; ileft; ipureintro; rfl
    · iapply walDanglingValid_nil cl none
  isplitr
  · ipureintro
    refine ⟨by simp [walCommitMono], Nat.le_refl _, Nat.le_refl _, by simp, ?_⟩
    intro m al h; simp at h
  isplitr
  · imodintro; iintro %j H; iexfalso; iexact H
  · imodintro; iintro %γd %j %h; cases h

/-- (I-W) `walHistH_crashK`'s companion: the new generation's `walPreH` of the WAL's directory, from the crash
(`walPreH_crash`), the history kept. -/
theorem walHistH_preCrash (h : WalH GF) (W' : WalFs.WalGS GF) (Hs : WalHist) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walHistH h Hs true ⊢
      WalFs.walCrashWal h.W W' ∗ walHistH h Hs true ∗ ∃ H0, WalFs.walPreH (W := W') h.dir H0 ∗
        (⌜walSrvHist H0 = Hs ∨ H0 = []⌝ ∨ WalFs.walPreH (W := h.W) h.dir H0) := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walHistH
  iintro ⟨Hcs, ⟨%d, Hd, Ha, #Hn, %hf⟩⟩
  have hH := hf.2.2.2.1
  icases WalFs.walPreH_crash h.W W' h.dir h.γ.inc d $$ Hcs Hd Hn with ⟨Hcs, Hd, %H0, #Hp, Hor⟩
  iframe Hcs
  isplitl [Hd Ha]
  · iexists d; iframe Hd Ha Hn; ipureintro; exact hf
  iexists H0; iframe Hp
  icases Hor with (%h0 | #Ho)
  · ileft; ipureintro
    rcases h0 with rfl | rfl
    · exact Or.inl hH
    · exact Or.inr rfl
  · iright; iexact Ho

/-- (I-W, option (A), WAL lead 39) **`walHistH_preCrash` of a WAL created this generation** (`walPreZ`, which `Create`'s
rename update gives): the new generation's `walPreH` of the directory is the server history `Hs` or `[]`, never the old
generation's element (`WalFs.walPreH_crashZ`). The fresh store's crash needs no old record. -/
theorem walHistH_preCrashZ (h : WalH GF) (W' : WalFs.WalGS GF) (Hs : WalHist) :
    letI := h.ext; letI := h.semOk; letI := h.has
    WalFs.walCrashWal h.W W' ∗ walHistH h Hs true ∗ WalFs.walPreZ (W := h.W) h.dir ⊢
      WalFs.walCrashWal h.W W' ∗ walHistH h Hs true ∗ ∃ H0, WalFs.walPreH (W := W') h.dir H0 ∗
        ⌜walSrvHist H0 = Hs ∨ H0 = []⌝ := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold walHistH
  iintro ⟨Hcs, ⟨%d, Hd, Ha, #Hn, %hf⟩, #Hz⟩
  have hH := hf.2.2.2.1
  icases WalFs.walPreH_crashZ h.W W' h.dir h.γ.inc d $$ Hcs Hd Hn Hz with ⟨Hcs, Hd, %H0, #Hp, %h0⟩
  iframe Hcs
  isplitl [Hd Ha]
  · iexists d; iframe Hd Ha Hn; ipureintro; exact hf
  iexists H0; iframe Hp
  ipureintro
  rcases h0 with rfl | rfl
  · exact Or.inl hH
  · exact Or.inr rfl

/-- (I-W) What the lent residue keeps of the record (persistent): the old generation's record at the area, and the
conversions of its hook and snapshot location to the cross-generation form. -/
def walPreKeepR (h : WalH GF) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (QF : GName → w64 → IProp GF) :
    IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop((∃ Hc : WalHist, walPreRecR h.toWalA γn.cl QF Hc ∗ walHistLb h Hc ∗
      WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc Hc.length) ∗
    ∃ γf : GName, □ (∀ j, νk.sd j -∗ QF γf j) ∗
      □ (∀ γd j, ⌜γn.snapLoc id = some γd⌝ -∗ snapSaved γd j -∗ QF γf j) ∗ ⌜∃ γd, γn.snapLoc id = some γd⌝)

instance walPreKeepR_persistent (h : WalH GF) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (QF : GName → w64 → IProp GF) : Persistent (walPreKeepR h γn id νk QF) := by
  unfold walPreKeepR; infer_instance

/-- (I-W) **`WalU.walRestRep` with its history named** (`Hc`, the at-rest history the area's record is stated at): the
saved arm's files at `Hc`; the blank arm's disk at a history whose server records are `Hc`, or (G1, ledger W45
Addendum 9) the torn blank arm's closed files at `Hc` (`walFilesZ` with its history named: nothing written); `.none` at
`Hc = []`. Forgetting `Hc` gives `walRestRep` (`walRestRepH_rep`). -/
def walRestRepH (a : WalA GF) (Hc : WalHist) : WalAbs → IProp GF
  | .none => iprop(WalU.walNoneL a ∗ ⌜Hc = []⌝)
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ ((∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
        WalFs.walNamed a.dir i ∗ ⌜walNoSaveD d ∧ d.metadata = md ∧ walSrvHist d.H = Hc⌝) ∨
        (∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ Hc false ∗
          ⌜walNz Hc = [] ∧ md = walMetaEnc id cid⌝ ∗ WalFs.walPreLone a.W a.dir)))
  | .made md (c :: H) m =>
      iprop(∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ Hc false ∗
        ⌜md = walMetaEnc id cid ∧ m = (walNz Hc).length ∧ c :: H = walReadsOf Hc⌝)

omit sem wal_sem package_sem in
theorem walRestRepH_rep (a : WalA GF) (Hc : WalHist) (w : WalAbs) :
    walRestRepH a Hc w ⊢ WalU.walRestRep a w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepH, WalU.walRestRep]
    iintro ⟨H, -⟩; iexact H
  · simp only [walRestRepH, WalU.walRestRep]
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iintro ⟨%hm, Hr⟩
    isplitr
    · ipureintro; exact hm
    icases Hr with (⟨%i, %d, Hd, Hc, Hn, %hd⟩ | ⟨%i, %σ, %id, %cid, Hf, %hz, #Hl⟩)
    · ileft
      iexists i, d
      iframe Hd Hc Hn
      ipureintro; exact ⟨hd.1, hd.2.1⟩
    · iright
      iexists i, σ, id, cid
      iframe Hl
      isplitl
      · iunfold Perennial.EtcdGrove.Robust.walFilesZ
        iexists Hc
        iframe Hf
        ipureintro; exact hz.1
      · ipureintro; exact hz.2
  · simp only [walRestRepH, WalU.walRestRep]
    iintro ⟨%i, %σ, %id, %cid, Hf, %hp⟩
    iexists i, σ, id, cid, Hc
    iframe Hf
    ipureintro; exact hp

/-- A saved at-rest WAL with its history named is at some incarnation, at that history. -/
theorem walRestRepH_at (a : WalA GF) (Hc : WalHist) (w : WalAbs) (hs : walSavedAbs w) :
    walRestRepH a Hc w ⊢ ∃ i, walRestRepAt a i Hc w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · cases hs
  · cases hs
  simp only [walRestRepH, walRestRepAt]
  iintro ⟨%i, %σ, %id, %cid, Hf, %hp⟩
  iexists i, σ, id, cid
  iframe Hf
  ipureintro; exact hp

/-- (I-W; WAL lead 75, the T3 flag's incarnation tie) **`walRestRepH` at a named incarnation `i`**: each `made` arm's
files at `i`; `.none` names no files and ignores `i`. The torn flag's owner (`walRestWM`) binds `i` once, beside the
flag (`tornFlagR γT a i Hc`), so that the flag's torn fact is about the files at rest (`walRestRepH_iff`). -/
def walRestRepHI (a : WalA GF) (i : Nat) (Hc : WalHist) : WalAbs → IProp GF
  | .none => iprop(WalU.walNoneL a ∗ ⌜Hc = []⌝)
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ ((∃ (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
        WalFs.walNamed a.dir i ∗ ⌜walNoSaveD d ∧ d.metadata = md ∧ walSrvHist d.H = Hc⌝) ∨
        (∃ (σ : StorContents) (id cid : w64), walFilesK a id cid i σ Hc false ∗
          ⌜walNz Hc = [] ∧ md = walMetaEnc id cid⌝ ∗ WalFs.walPreLone a.W a.dir)))
  | .made md (c :: H) m =>
      iprop(∃ (σ : StorContents) (id cid : w64), walFilesK a id cid i σ Hc false ∗
        ⌜md = walMetaEnc id cid ∧ m = (walNz Hc).length ∧ c :: H = walReadsOf Hc⌝)

omit sem wal_sem package_sem in
/-- (WAL lead 75) `walRestRepH` is `walRestRepHI` at some incarnation. -/
theorem walRestRepH_iff (a : WalA GF) (Hc : WalHist) (w : WalAbs) :
    walRestRepH a Hc w ⊣⊢ ∃ i, walRestRepHI a i Hc w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepH, walRestRepHI]
    constructor
    · iintro H; iexists 0; iexact H
    · iintro ⟨%i, H⟩; iexact H
  · simp only [walRestRepH, walRestRepHI]
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    constructor
    · iintro ⟨%hm, Hr⟩
      icases Hr with (⟨%i, %d, Hd⟩ | ⟨%i, Hf⟩)
      · iexists i; isplitr; · ipureintro; exact hm
        ileft; iexists d; iexact Hd
      · iexists i; isplitr; · ipureintro; exact hm
        iright; iexact Hf
    · iintro ⟨%i, %hm, Hr⟩
      isplitr; · ipureintro; exact hm
      icases Hr with (⟨%d, Hd⟩ | Hf)
      · ileft; iexists i, d; iexact Hd
      · iright; iexists i; iexact Hf
  · simp only [walRestRepH, walRestRepHI]
    constructor
    · iintro ⟨%i, Hf⟩; iexists i; iexact Hf
    · iintro ⟨%i, Hf⟩; iexists i; iexact Hf

omit sem wal_sem package_sem in
/-- (WAL lead 75) **A history that wrote something is the saved arm** (`walRestRepAt`): both blank arms have
`walNz Hc = []` (arm 1 by `walNoSaveD`'s `d.H = []`, arm 2 by its own premise), and `.none` has `Hc = []`. -/
theorem walRestRepHI_set (a : WalA GF) (i : Nat) (Hc : WalHist) (w : WalAbs) :
    walRestRepHI a i Hc w ∗ ⌜walNz Hc ≠ []⌝ ⊢ walRestRepAt a i Hc w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepHI, walRestRepAt]
    iintro ⟨⟨-, %h⟩, %hz⟩
    subst h; exact (hz (by simp [walNz])).elim
  · simp only [walRestRepHI, walRestRepAt]
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iintro ⟨⟨%hm, Hr⟩, %hz⟩
    icases Hr with (⟨%d, -, -, -, %hd⟩ | ⟨%σ, %id, %cid, -, %h, -⟩)
    · obtain ⟨⟨h0, -⟩, -, h2⟩ := hd
      subst h2; rw [h0] at hz; exact (hz (by simp [walNz, walSrvHist])).elim
    · exact (hz h.1).elim
  · simp only [walRestRepHI, walRestRepAt]
    iintro ⟨Hf, -⟩; iexact Hf

omit sem wal_sem package_sem in
/-- (WAL lead 78) A saved WAL's representation at a named incarnation is the saved arm. -/
theorem walRestRepHI_at (a : WalA GF) (i : Nat) (Hc : WalHist) (w : WalAbs) (hs : walSavedAbs w) :
    walRestRepHI a i Hc w ⊢ walRestRepAt a i Hc w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · cases hs
  · cases hs
  simp only [walRestRepHI, walRestRepAt]
  iintro Hf; iexact Hf

omit sem wal_sem package_sem in
/-- (WAL lead 78) The saved arm is the representation at its incarnation. -/
theorem walRestRepAt_HI (a : WalA GF) (i : Nat) (Hc : WalHist) (w : WalAbs) :
    walRestRepAt a i Hc w ⊢ walRestRepHI a i Hc w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepAt]; iintro H; iexfalso; iexact H
  · simp only [walRestRepAt]; iintro H; iexfalso; iexact H
  simp only [walRestRepHI, walRestRepAt]
  iintro Hf; iexact Hf

include sem wal_sem in
/-- (I-W) **`storeR_allocW33` from the at-rest WAL with its record** (`walRestWR`'s parts at the ambient generation):
`storeR_allocW33At` at the record's area and history, and the store's record `storeRecR` (ruling 3). -/
theorem storeR_allocW33R (ℓ : WalU.WalLoc) (a : WalA GF) (Hc : WalHist) (cl : Cluster) (id : w64)
    (sd : w64 → IProp GF) (QF : GName → w64 → IProp GF) (γd γf : GName) (w : WalAbs)
    (S : RaftState) (σ : StorContents) (C : List LogEntry) (A : List Nat) (E : CoPset) (hs : walSavedAbs w)
    (hσ : w.contents? = some σ) (hb : savedBootR cl id w)
    (hW : Perennial.EtcdGrove.Skel.Model.WOk (P := skelP) C (walOf w) A) (γb : GName) (x : CrashNames) (i : Nat)
    (γT : GName) :
    ⊢ monoNatAuthOwn γb 1 σ.commit -∗ WalU.walAreaRest (GF := GF) a ℓ -∗ walRestRepHI a i Hc w -∗
      tornFlagR γT a i Hc -∗ walPreRecR a cl QF Hc -∗ walDangR cl QF Hc -∗ skelClb (GF := GF) cl C -∗
      (□ ∀ j, ⌜j ∈ A⌝ → Perennial.EtcdGrove.Robust.SDK sd j) -∗ raftState cl id S -∗
      □ wal.crashImageR (GF := GF) cl S σ ={E}=∗
      ∃ (γw : GName), storeBindR γw γb x ∗ walAbsU (GF := GF) γw (1 : Qp).half w ∗ WalU.walHandedU γw ∗
        token (GF := GF) (WalU.auxOf γw).1 ∗ sdAtR γw γd γf ∗ storeInvR a γw cl id sd sloc ∗ WalU.walAreaKeepU ℓ a ∗
        walAreaFreshAK a ℓ.dir ∗ allocPendR γw (1 : Qp).half ∗ storeRecR a γw cl QF ∗ ∃ i : Nat,
          ghostVar (GF := GF) (WalU.auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗ histSR γw Hc S ∗
          tornAtR γw a i ∗ ⌜∃ md, w = walAbsOfHist md Hc Hc.length⌝ ∗ codeFlagR γw ∗ (∃ γm, tornNmR γw γT γm) := by
  iintro Hb Har Hrep Hfl #Hrec #Hdg #HC #HA HS #Hci
  ihave Hrep := walRestRepHI_at a i Hc w hs $$ Hrep
  imod storeR_allocW33At ℓ a i Hc cl id sd γd γf w S σ C A E hs hσ hb hW γb x γT $$ Hb Har Hrep Hfl HC HA HS Hci with
    ⟨%γw, Hbind, Hw, Hh, Htk, Hsd, Hinv, Hkeep, Hfr, Hpend, Hpin, #Hhist, Htorn, %hwa, Hcf, Hnm⟩
  imodintro
  iexists γw
  iframe Hbind Hw Hh Htk Hsd Hinv Hkeep Hfr Hpend
  isplitr [Hpin Htorn Hcf Hnm]
  · iunfold storeRecR
    iexists Hc
    iframe Hrec Hdg
    iapply histSR_histAtR γw Hc S $$ Hhist
  iexists i
  iframe Hpin Hhist Htorn Hcf Hnm
  ipureintro; exact hwa

/-- (I-W) **`walPreKeepR`'s record half at the handoff** (WAL lead 10): the store's record (`storeRecR`, at its history
at rest `Hs0`) holds at the lent handle `h` of the store's area, at `Hs0` itself, a synced prefix of `h`'s history by the
store's anchor (`storeAnchorR`'s `Hs0 <+: Hp.take n`, with `storeDurR`'s `walHistLb h Hp` and synced mark `n`). -/
theorem storeRecR_keep (a : WalA GF) (γw : GName) (cl : Cluster) (QF : GName → w64 → IProp GF) (h : WalH GF)
    (ha : h.toWalA = a) (Hs0 Hp : WalHist) (n : Nat) (hanc : Hs0 <+: Hp.take n) :
    letI := h.ext; letI := h.semOk; letI := h.has
    storeRecR a γw cl QF ∗ histAtR γw Hs0 ∗ walHistLb h Hp ∗ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc n ⊢
      ∃ Hc : WalHist, walPreRecR h.toWalA cl QF Hc ∗ walHistLb h Hc ∗
        WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc Hc.length := by
  letI := h.ext; letI := h.semOk; letI := h.has
  subst ha
  iintro ⟨#Hr, #Hat, #Hlb, #Hsy⟩
  iunfold storeRecR at Hr
  icases Hr with ⟨%Hs1, #Hat1, #Hrec, -⟩
  ihave %he := histAtR_agree γw Hs1 Hs0 $$ Hat1 Hat
  subst he
  have hp : Hs1 <+: Hp := hanc.trans (List.take_prefix _ _)
  have hl : Hs1.length ≤ n := Nat.le_trans hanc.length_le (List.length_take_le _ _)
  iexists Hs1
  iframe Hrec
  isplitl
  · iunfold walHistLb at Hlb
    iunfold walHistLb
    icases Hlb with (%h0 | ⟨%H0, #Hm, %hp0⟩)
    · ileft; ipureintro; subst h0; exact List.prefix_nil.mp hp
    · iright; iexists H0; iframe Hm; ipureintro; exact hp.trans hp0
  · iapply WalFs.walSyncedLb_mono (W := h.W) h.dir h.γ.inc n Hs1.length hl $$ Hsy

/-- (I-W) **The member's conversions** (WAL lead 12; `walPreKeepR`'s second half at the member's hook `sd` and snapshot
location `sloc`, the restart store's `storeInvR` parameters): the hook's certificates and the snapshot location's saved
snapshots, in the member's cross-generation form `QF` at one floor name `γf`; (WAL lead 18) and the location defined
(the member's rows: `snapLoc id = some γsd`), so the post-handoff crash converts its dangling records. Persistent; a member fact (its producer is
the member's `QF`). -/
def walPreConvR (sd : w64 → IProp GF) (sloc : Option GName) (QF : GName → w64 → IProp GF) : IProp GF :=
  iprop(∃ γf : GName, □ (∀ j, sd j -∗ QF γf j) ∗ □ (∀ γd j, ⌜sloc = some γd⌝ -∗ snapSaved γd j -∗ QF γf j) ∗
    ⌜∃ γd, sloc = some γd⌝)

instance walPreConvR_persistent (sd : w64 → IProp GF) (sloc : Option GName) (QF : GName → w64 → IProp GF) :
    Persistent (walPreConvR sd sloc QF) := by
  unfold walPreConvR; infer_instance

/-- (I-W) **`walPreKeepR` at the handoff** (WAL lead 12): the record half from the store's record and anchor
(`storeRecR_keep`), the conversions from the member's (`walPreConvR`), at the lent node's names: its cluster, hook and
snapshot location are the store's (`storeDurR`'s `γn.cl = cl`, `νk.sd = sd`, and `storeAnchorR`'s `γn.snapLoc id =
sloc`). -/
theorem walPreKeepR_of (a : WalA GF) (γw : GName) (cl : Cluster) (QF : GName → w64 → IProp GF) (h : WalH GF)
    (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (sd : w64 → IProp GF) (sloc : Option GName)
    (ha : h.toWalA = a) (hcl : γn.cl = cl) (hsd : νk.sd = sd) (hsl : γn.snapLoc id = sloc)
    (Hs0 Hp : WalHist) (n : Nat) (hanc : Hs0 <+: Hp.take n) :
    letI := h.ext; letI := h.semOk; letI := h.has
    storeRecR a γw cl QF ∗ histAtR γw Hs0 ∗ walHistLb h Hp ∗ WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc n ∗
      walPreConvR sd sloc QF ⊢ walPreKeepR h γn id νk QF := by
  letI := h.ext; letI := h.semOk; letI := h.has
  subst hcl hsd hsl
  iintro ⟨#Hr, #Hat, #Hlb, #Hsy, #Hcv⟩
  iunfold walPreKeepR
  isplitl
  · iapply storeRecR_keep a γw γn.cl QF h ha Hs0 Hp n hanc
    iframe Hr Hat Hlb Hsy
  · iunfold walPreConvR at Hcv
    icases Hcv with ⟨%γf, #H1, #H2, %hs⟩
    iexists γf
    iframe H1 H2
    ipureintro; exact hs

omit sem wal_sem package_sem in
/-- (I-W) **`WalU.walRestRep` with its history named**: every at-rest representation is `walRestRepH` at some history
(the converse of `walRestRepH_rep`). -/
theorem walRestRep_H (a : WalA GF) (w : WalAbs) : WalU.walRestRep a w ⊢ ∃ Hc, walRestRepH a Hc w := by
  rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩
  · simp only [walRestRepH, WalU.walRestRep]
    iintro H
    iexists ([] : WalHist)
    iframe H
    ipureintro; rfl
  · simp only [walRestRepH, WalU.walRestRep]
    letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    iintro ⟨%hm, Hr⟩
    icases Hr with (⟨%i, %d, Hd, Hc, Hn, %hd⟩ | ⟨%i, %σ, %id, %cid, Hf, %hz, #Hl⟩)
    · iexists walSrvHist d.H
      isplitr
      · ipureintro; exact hm
      ileft
      iexists i, d
      iframe Hd Hc Hn
      ipureintro; exact ⟨hd.1, hd.2, rfl⟩
    · iunfold Perennial.EtcdGrove.Robust.walFilesZ at Hf
      icases Hf with ⟨%Hc, Hf, %hz0⟩
      iexists Hc
      isplitr
      · ipureintro; exact hm
      iright
      iexists i, σ, id, cid
      iframe Hf Hl
      ipureintro; exact ⟨hz0, hz⟩
  · simp only [walRestRepH, WalU.walRestRep]
    iintro ⟨%i, %σ, %id, %cid, %Hc, Hf, %hp⟩
    iexists Hc, i, σ, id, cid
    iframe Hf
    ipureintro; exact hp

/-- (I-W, I-S; WAL lead 57, WAL lead 78) **The member's at-rest WAL** (`ImgR.RestW` at the member): `WalU.walRestW` at a
history `Hc` and incarnation `i` of its representation (`walRestRepHI`), the member's torn flag `γT` at the same area,
incarnation and history (`tornFlagR`: set only at a torn incarnation with a history that wrote something), and
`walRestWR`'s record of that history (`walPreRecR`, `walDangR`, `walSelfR`) for a saved WAL. A WAL without a `Save` (`.none`,
the blank images) is never opened by a restart (`walOpen` takes `walSavedAbs`), and its next images are blank again or the
fresh store's crash: it needs no record, and its flag is clear (`walRestRepHI_set`). One fact in every phase. -/
def walRestWM (ℓ : WalU.WalLoc) (cl : Cluster) (QF : GName → w64 → IProp GF) (γT : GName) (w : WalAbs) : IProp GF :=
  iprop(∃ (a : WalA GF) (Hc : WalHist) (i : Nat), WalU.walAreaRest a ℓ ∗ walRestRepHI a i Hc w ∗ tornFlagR γT a i Hc ∗
    (⌜walSavedAbs w⌝ -∗ walPreRecR a cl QF Hc ∗ walDangR cl QF Hc ∗ walSelfR cl QF Hc))

omit sem wal_sem package_sem in
/-- The member's at-rest WAL forgets its record, and gives back its flag's authority: clear unless the WAL is saved. -/
theorem walRestWM_rest (ℓ : WalU.WalLoc) (cl : Cluster) (QF : GName → w64 → IProp GF) (γT : GName) (w : WalAbs) :
    walRestWM ℓ cl QF γT w ⊢ WalU.walRestW ℓ w ∗ ∃ n, monoNatAuthOwn γT 1 n ∗ ⌜¬ walSavedAbs w → n = 0⌝ := by
  iunfold walRestWM
  iintro ⟨%a, %Hc, %i, Har, Hrep, Hfl, -⟩
  icases tornFlagR_cases γT a i Hc $$ Hfl with (Ha | ⟨Ha, -, %hz⟩)
  · isplitl [Har Hrep]
    · iunfold WalU.walRestW
      iexists a
      iframe Har
      iapply walRestRepH_rep a Hc w
      iapply (walRestRepH_iff a Hc w).2
      iexists i; iexact Hrep
    iexists 0; iframe Ha; ipureintro; intro; rfl
  · ihave Hset := walRestRepHI_set a i Hc w $$ [Hrep]
    · iframe Hrep; ipureintro; exact hz
    ihave %hsv : ⌜walSavedAbs w⌝ $$ [Hset]
    · rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestRepAt]
      · iexfalso; iexact Hset
      · iexfalso; iexact Hset
      · ipureintro; trivial
    isplitl [Har Hset]
    · iunfold WalU.walRestW
      iexists a
      iframe Har
      iapply walRestRepH_rep a Hc w
      iapply (walRestRepH_iff a Hc w).2
      iexists i
      iapply walRestRepAt_HI a i Hc w $$ Hset
    iexists 1; iframe Ha; ipureintro; intro h; exact absurd hsv h

omit sem wal_sem package_sem in
/-- (WAL lead 81; `ImgR.Specs.nrBlank` at the member) **The flag's lower bound names a saved WAL**: set, the flag's
history wrote something (`tornFlagR_lb`), so the files at rest are the saved arm (`walRestRepHI_set`). -/
theorem walRestWM_nr (ℓ : WalU.WalLoc) (cl : Cluster) (QF : GName → w64 → IProp GF) (γT : GName) (w : WalAbs) :
    walRestWM ℓ cl QF γT w ∗ monoNatLbOwn γT 1 ⊢ walRestWM ℓ cl QF γT w ∗ ⌜walSavedAbs w⌝ := by
  iintro ⟨Hw, #Hlb⟩
  iunfold walRestWM at Hw
  icases Hw with ⟨%a, %Hc, %i, Har, Hrep, Hfl, Hrec⟩
  icases tornFlagR_lb γT a i Hc $$ Hfl Hlb with ⟨Hfl, -, %hz⟩
  ihave Hset := walRestRepHI_set a i Hc w $$ [Hrep]
  · iframe Hrep; ipureintro; exact hz
  ihave %hsv : ⌜walSavedAbs w⌝ $$ [Hset]
  · rcases w with _ | ⟨md, _ | ⟨c, H⟩, m⟩ <;> simp only [walRestRepAt]
    · iexfalso; iexact Hset
    · iexfalso; iexact Hset
    · ipureintro; trivial
  isplitl
  · iunfold walRestWM
    iexists a, Hc, i
    iframe Har Hfl Hrec
    iapply walRestRepAt_HI a i Hc w $$ Hset
  ipureintro; exact hsv

omit sem wal_sem package_sem in
/-- A WAL without a `Save` with the flag clear is the member's at-rest WAL with no record. -/
theorem walRestWM_of_unsaved (ℓ : WalU.WalLoc) (cl : Cluster) (QF : GName → w64 → IProp GF) (γT : GName) (w : WalAbs)
    (hs : ¬ walSavedAbs w) : WalU.walRestW ℓ w ∗ monoNatAuthOwn γT 1 0 ⊢ walRestWM ℓ cl QF γT w := by
  iunfold WalU.walRestW
  iintro ⟨⟨%a, Har, Hrep⟩, Ha⟩
  icases walRestRep_H a w $$ Hrep with ⟨%Hc, Hrep⟩
  icases (walRestRepH_iff a Hc w).1 $$ Hrep with ⟨%i, Hrep⟩
  iunfold walRestWM
  iexists a, Hc, i
  iframe Har Hrep
  isplitl [Ha]
  · iapply tornFlagR_clear γT a i Hc $$ Ha
  iintro %h
  exact (hs h).elim

end defs

section img
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-W; WAL lead 25) The record reads only the global ghost state: it moves between generations. -/
theorem walPreRecR_gen (L0 L1 : GooseLocalGS GF) (a : WalA GF) (cl : Cluster) (QF : GName → w64 → IProp GF)
    (Hc : WalHist) :
    walPreRecR (hG := ⟨G, L0⟩) a cl QF Hc ⊢ walPreRecR (hG := ⟨G, L1⟩) a cl QF Hc := .rfl

/-- (I-W; WAL lead 25) The same for the dangling records. -/
theorem walDangR_gen (L0 L1 : GooseLocalGS GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) :
    walDangR (hG := ⟨G, L0⟩) cl QF Hc ⊢ walDangR (hG := ⟨G, L1⟩) cl QF Hc := .rfl

/-- (I-W) **`WalU.walRestW` with the record**: the at-rest WAL with its cross-generation record at the same area, at the
representation's own history; (WAL lead 16, ruling A of #92 7675313864) and that history's dangling snapshot records
valid (`walDangR`; the post-handoff crash has it from raft's owner's certificates: `walHistCertsK_dangling`); (WAL
lead 32) and that history's own certificate (`walSelfR`), for the at-rest crash. -/
def walRestWR (L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (cl : Cluster) (QF : GName → w64 → IProp GF) (w : WalAbs) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L'⟩
  iprop(∃ (a : WalA GF) (Hc : WalHist), WalU.walAreaRest a ℓ ∗ walRestRepH a Hc w ∗ walPreRecR a cl QF Hc ∗
    walDangR cl QF Hc ∗ walSelfR cl QF Hc)

/-- (ii) **`walU_lentImg_rest` keeping the record**, with the base relation: the next generation's history
`Hs.take j` covers the crashed history's base `n` (`n ≤ j`), and the old record's history `Hc` (`walHistLb`, synced). -/
theorem walU_lentImg_restP (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (h : WalH GF) (m : Nat) (QF : GName → w64 → IProp GF) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI := srvStor (GF := GF) γn;
    ⊢ (crashed (hC := (atCtx L).goose_crashGS) -∗ |={⊤}=> walLentImgK L ℓ h m ∗ walPreKeepR h γn id νk QF) -∗
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L')) -∗
      crashed (hC := (atCtx L).goose_crashGS) ={⊤}=∗
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V') ∗ ∀ (Hs : WalHist) (n : Nat),
        ⌜n = 0 → snapLone Hs⌝ -∗ walHistCertsK γn.cl (γn.snapLoc id) νk.sd Hs n -∗
        (∃ c : Nat, rnCommitFrozen νk.γc c ∗ ⌜CommitBndK Hs n c ∧ walCommitMono Hs ∧ n ≤ Hs.length ∧
          ∀ k, n ≤ k → k ≤ Hs.length → ∃ σ, walRead (Hs.take k) = some σ⌝) -∗ walHistH h Hs true -∗
        (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n)
        ={(⊤ \ ↑rnDurKN) \ ↑walHistKN}=∗ walHistH h Hs true ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
          ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
              walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j)⌝ -∗
            walRestWR L' ℓ γn.cl QF (walAbsOfHist h.md (Hs.take j) j) ∗
              ⌜∃ H m, walAbsOfHist h.md (Hs.take j) j = WalAbs.made h.md H m⌝ := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γn
  iintro HWS ⟨Hrest, #Hos⟩ #Hcr
  imod HWS $$ Hcr with ⟨Hk, #Hkeep⟩
  iunfold walLentImgK at Hk
  icases Hk with ⟨#Hkp, Hct, Hl, %hm, #Hsh⟩
  iunfold walPreKeepR at Hkeep
  icases Hkeep with ⟨⟨%Hc, #Hold, #HcLb, #HcSy⟩, %γf, #Hsd, #Hsl, %hsome⟩
  obtain ⟨γd, hγd⟩ := hsome
  imod WalU.walU_crashAreaR L L' ℓ Q hQ V' h.R h.toWalA $$ Hkp Hct Hcr Hos Hsh Hrest with ⟨Hin, %W', Hcw, Har⟩
  imodintro
  isplitl [Hin]
  · iexists h.R; iexact Hin
  iintro %Hs %n %_ #Hhc #Hfz HH #Hn
  icases Hfz with ⟨%c, -, %hfz⟩
  iunfold walLentAt at Hl
  icases Hl with ⟨⟨%p, %Hp, #Hm, #Hlb, %hpm⟩, %hl⟩
  obtain ⟨-, id', cid, hid⟩ := hl
  -- (ii) the new generation's pre-crash history of the directory, before the files' crash takes the view
  icases walHistH_preCrash h W' Hs $$ [Hcw HH] with ⟨Hcw, HH, %H0, #Hp0, #Hor⟩
  · iframe Hcw HH
  icases walHistH_lb_agree h Hs Hp true $$ [HH Hlb] with ⟨HH, %hpre⟩
  · iframe HH Hlb
  icases walHistH_lb_agree h Hs Hc true $$ [HH HcLb] with ⟨HH, %hcpre⟩
  · iframe HH HcLb
  ihave #Hk2 : (letI := h.ext; letI := h.semOk; letI := h.has; letI := h.W;
      WalFs.walSyncedLb h.dir h.γ.inc (max (max n p) Hc.length)) $$ []
  · rcases Nat.le_total (max n p) Hc.length with h1 | h1
    · rw [Nat.max_eq_right h1]; iexact HcSy
    · rw [Nat.max_eq_left h1]
      rcases Nat.le_total n p with hnm | hmn
      · rw [Nat.max_eq_right hnm]; iexact Hm
      · rw [Nat.max_eq_left hmn]; iexact Hn
  icases walHistH_crashK h W' Hs (max (max n p) Hc.length) id' cid hid $$ [Hcw HH Hk2] with ⟨HH, %j, %hj, Hf⟩
  · iframe Hcw HH Hk2
  have hnj : n ≤ j := by have := hj.1; omega
  ihave #Hdg0 := walHistCertsK_dangling γn.cl (γn.snapLoc id) νk.sd Hs n j hnj hj.2 $$ Hhc
  ihave #Hdg := walDangR_of (GF := GF) γn.cl (γn.snapLoc id) γd γf hγd QF (Hs.take j) $$ [Hdg0 Hsl]
  · iframe Hdg0 Hsl
  have hcj : Hc <+: Hs.take j := by
    have hl : Hc.length ≤ j := by have := hj.1; omega
    have h1 : Hc = Hs.take Hc.length := by
      obtain ⟨t, rfl⟩ := hcpre
      simp
    have e2 : Hs.take Hc.length = (Hs.take j).take Hc.length := by rw [List.take_take]; congr 1; omega
    rw [h1, e2]
    exact List.take_prefix _ _
  ihave #Hrec : walPreRecR { h.toWalA with W := W' } γn.cl QF (Hs.take j) $$ []
  · iunfold walPreRecR
    imodintro
    iintro %H1 #Hp1
    ihave %he := WalFs.walPreH_agree (W := W') h.dir H0 H1 $$ Hp0 Hp1
    subst he
    icases Hor with (%hor | #Ho)
    · rcases hor with hs | rfl
      · iunfold walPreCertsR
        iexists hG.goose_localGS
        imodintro
        iunfold walPreCertsAt
        iexists γf, γn.snapLoc id, νk.sd, n, Hs.length
        rw [hs, List.take_length]
        iframe Hsd Hsl
        isplitl
        · iapply walHistCertsKQ_of_K γn.cl (γn.snapLoc id) γd γf hγd νk.sd QF Hs n
          iframe Hhc Hsl
        ipureintro
        refine ⟨hfz.2.1, hfz.2.2.1, Nat.le_refl _, ?_, fun m al h => by simp at h⟩
        have e2 : Hs.take n = (Hs.take j).take n := by rw [List.take_take]; congr 1; omega
        rw [e2]; exact List.take_prefix _ _
      · iapply walPreCertsR_nil _ _ γf
    · iunfold walPreRecR at Hold
      iapply walPreCertsR_mono γn.cl QF Hc (Hs.take j) hcj H0
      iapply Hold $$ %H0 Ho
  -- (WAL lead 32) the kept cut's own certificate: the owner's certificates of `Hs`, cut at `j`
  have hjl : (Hs.take j).length = j := by simp only [List.length_take]; have := hj.2; omega
  ihave #Hself : walSelfR γn.cl QF (Hs.take j) $$ []
  · iunfold walSelfR
    imodintro
    iintro %H0' %hs'
    iunfold walPreCertsR
    iexists hG.goose_localGS
    imodintro
    iunfold walPreCertsAt
    iexists γf, γn.snapLoc id, νk.sd, n, j
    have ejj : (Hs.take j).take j = Hs.take j := by rw [List.take_take, Nat.min_self]
    rw [hs', ejj]
    iframe Hsd Hsl
    isplitl
    · iapply walHistCertsKQ_take _ _ _ _ Hs n j hnj
      iapply walHistCertsKQ_of_K γn.cl (γn.snapLoc id) γd γf hγd νk.sd QF Hs n
      iframe Hhc Hsl
    ipureintro
    refine ⟨walCommitMono_take hfz.2.1 j, hnj, by rw [hjl]; exact Nat.le_refl _, List.take_prefix _ _, ?_⟩
    intro m al h
    rw [List.drop_eq_nil_of_le (by rw [hjl]; exact Nat.le_refl _)] at h
    simp at h
  imodintro
  iframe HH
  iexists j
  isplitr
  · ipureintro; exact ⟨hnj, hj.2⟩
  iintro %σ %hσ
  ihave HF := Hf $$ %σ %hσ
  have hsub : Hp.take p <+: Hs.take j := by
    have h1 : Hp.take p = Hs.take p := by
      obtain ⟨t, rfl⟩ := hpre
      rw [List.take_append_of_le_length hpm.1]
    have e2 : Hs.take p = (Hs.take j).take p := by rw [List.take_take]; congr 1; omega
    rw [h1, e2]
    exact List.take_prefix _ _
  have hne : walNz (Hs.take j) ≠ [] := by
    intro e
    have := Nat.le_trans hpm.2 (walNz_prefix hsub).length_le
    rw [e] at this; simp at this; omega
  obtain ⟨c, H, he⟩ := walAbsOfHist_cons h.md j hne
  have hr : c :: H = walReadsOf (Hs.take j) := by
    simp only [Perennial.EtcdGrove.Robust.walAbsOfHist] at he
    injection he with _ h2 _
    exact h2.symm
  isplitl
  · rw [he]
    iunfold walRestWR
    iexists { h.toWalA with W := W' }, Hs.take j
    iframe Har
    isplitl [HF]
    rotate_left
    · isplitl
      · iapply walPreRecR_gen (atCtx L) (atCtx L') $$ Hrec
      isplitl
      · iapply walDangR_gen (atCtx L) (atCtx L') $$ Hdg
      · iapply walSelfR_gen (atCtx L) (atCtx L') $$ Hself
    simp only [walRestRepH]
    iexists 0, σ, id', cid
    iframe HF
    ipureintro
    exact ⟨hid, by rw [List.take_take, Nat.min_self], hr⟩
  ipureintro; exact ⟨_, _, rfl⟩

/-- (ii) **The post-handoff crash keeping the record** (`walKeep_crashK_img` at `RestW := walRestWR`). -/
theorem walKeep_crashK_imgP (L L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (Q : Fs.OsState → Fs.OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st') (V' : Fs.Hist) (γn : SrvRaft) (id : w64)
    (νk : WalNamesK GF) (h : WalH GF) (m : Nat) (WLb : Nat → IProp GF) (QF : GName → w64 → IProp GF)
    (hWLb : letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; ∀ j, WLb j ⊢ rnCommitLb νk.γc j) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : CrashGS GF := (atCtx L).goose_crashGS;
    letI := srvStor (GF := GF) γn;
    walKeep_crash.spec (skelK (GF := GF) γn.cl) (SDK νk.sd) WLb (walHandedNz νk.ν)
      iprop(rnDurInvK γn id νk h ∗ isCluster γn.cl srvClusterN ∗ ∃ γw md, walHandedK νk γw md ∗ ⌜νk.rk = 0⌝)
      iprop(£ 1 ∗ token νk.tk ∗ nodeCrashTok γn.cl id νk.x ∗ token νk.ν.stop ∗
        (crashed (hC := (atCtx L).goose_crashGS) -∗ |={⊤}=> walLentImgK L ℓ h m ∗ walPreKeepR h γn id νk QF))
      iprop(Fs.crashRest Q (Fs.gooseOsGS (L := atCtx L)) (Fs.gooseOsGS (L := atCtx L')) [] false V' ∗
        Fs.osInv (L := atCtx L'))
      iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd ℓ.dd V')
      (fun w => iprop(walRestWR L' ℓ γn.cl QF w ∗ ⌜∃ H m, w = WalAbs.made h.md H m⌝)) (raftProtoX γn.cl id) := by
  letI hG : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  letI := srvStor (GF := GF) γn
  refine walKeep_crashK γn id νk h (fun w => iprop(walRestWR L' ℓ γn.cl QF w ∗ ⌜∃ H m, w = WalAbs.made h.md H m⌝))
    (raftProtoX γn.cl id) _ _ _ WLb hWLb (walU_lentImg_restP L L' ℓ Q hQ V' γn id νk h m QF) ?_
  intro S σ l Hc
  iintro HS Hv %hf #Hsc #Hl
  iapply (raftProtoX_of_crashW γn.cl id S σ l Hc h.md hf) $$ HS Hv Hsc Hl

/-- (WAL lead 57, WAL lead 78) `walRestWR` with the flag clear is the member's at-rest WAL (`walRestWM`) at generation
`L'`. -/
theorem walRestWM_of_R (L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (cl : Cluster) (QF : GName → w64 → IProp GF)
    (γT : GName) (w : WalAbs) :
    walRestWR L' ℓ cl QF w ∗ monoNatAuthOwn γT 1 0 ⊢ walRestWM (hG := ⟨G, atCtx L'⟩) ℓ cl QF γT w := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L'⟩
  iunfold walRestWR
  iintro ⟨⟨%a, %Hc, Har, Hrep, #Hr, #Hd, #Hs⟩, Ha⟩
  icases (walRestRepH_iff a Hc w).1 $$ Hrep with ⟨%i, Hrep⟩
  iunfold walRestWM
  iexists a, Hc, i
  iframe Har Hrep
  isplitl [Ha]
  · iapply tornFlagR_clear γT a i Hc $$ Ha
  iintro -
  iframe Hr Hd Hs

/-- (WAL lead 78) **A torn WAL at rest with its record is the member's at-rest WAL with the flag set**: the files at
incarnation `i` and history `Hc` (`walRestRepAt`), the flag set there (`tornFlagR_crash_set`'s output), and the record. -/
theorem walRestWM_of_torn (L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (cl : Cluster) (QF : GName → w64 → IProp GF)
    (γT : GName) (a : WalA GF) (i : Nat) (Hc : WalHist) (w : WalAbs) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L'⟩;
    WalU.walAreaRest a ℓ ∗ walRestRepAt a i Hc w ∗ tornFlagR γT a i Hc ∗ walPreRecR a cl QF Hc ∗ walDangR cl QF Hc ∗
      walSelfR cl QF Hc ⊢ walRestWM ℓ cl QF γT w := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L'⟩
  iintro ⟨Har, Hrep, Hfl, #Hr, #Hd, #Hs⟩
  iunfold walRestWM
  iexists a, Hc, i
  iframe Har Hfl
  isplitl [Hrep]
  · iapply walRestRepAt_HI a i Hc w $$ Hrep
  iintro -
  iframe Hr Hd Hs

end img

section scan
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
open WalKeepR WalEnc WalFs

/-- (WAL lead 18) The non-empty saved states of `X` have commits at most `c`. -/
def SavesLe (c : Nat) (X : WalHist) : Prop :=
  ∀ h es, WalOpG.save h es ∈ X → ¬ hsEmptyP h → uint.nat h.Commit' ≤ c

theorem foldHS_le (c : Nat) : ∀ (X : WalHist) (p : HardStateM), uint.nat p.Commit' ≤ c → SavesLe c X →
    uint.nat (X.foldl opHS p).Commit' ≤ c
  | [], p, hp, _ => hp
  | o :: X, p, hp, hX => by
    have hX' : SavesLe c X := fun h es hm he => hX h es (List.mem_cons_of_mem _ hm) he
    cases o with
    | save h es =>
      have hq : uint.nat (phsNext p h).Commit' ≤ c := by
        by_cases he : hsEmptyP h
        · rw [phsNext_empty _ _ he]; exact hp
        · have e : phsNext p h = h := by unfold phsNext; exact if_neg he
          rw [e]; exact hX h es List.mem_cons_self he
      exact foldHS_le c X _ hq hX'
    | snap m al => exact foldHS_le c X p hp hX'
    | drop d => exact foldHS_le c X p hp hX'

theorem lastHS_le (c : Nat) (X : WalHist) (hX : SavesLe c X) : uint.nat (walLastHS X).Commit' ≤ c := by
  rw [walLastHS_eq_foldl]
  exact foldHS_le c X hsZero (by simp [hsZero]) hX

/-- Every non-empty saved state of a history with monotone commits is at most its last commit. -/
theorem save_le_last (I : WalHist) (hm : walCommitMono I) : SavesLe (uint.nat (walLastHS I).Commit') I := by
  intro h es hmem he
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hmem
  have e1 : walLastHS (I.take (j + 1)) = h := by
    rw [List.take_succ_eq_append_getElem hj, hjv, walLastHS_snoc_saveP]
    unfold phsNext; exact if_neg he
  have := walCommitMono_take_le hm (j := j + 1) (by omega)
  rw [e1] at this; exact this

theorem savesLe_toM (H0 : List (WalOpG WalEnt)) (c : Nat) (h : SavesLe c (walSrvHist H0)) :
    SavesLe c (H0.map WalOpG.toM) := by
  intro hs es hm he
  have := List.mem_map_of_mem (f := walOpMapE walEntUnwrap) hm
  exact h hs (es.map walEntUnwrap) (by unfold walSrvHist; exact this) he

/-- **The scan's last commit is at most `H0`'s**: its records are `H0`'s (the at-rest ones, a non-empty prefix) or
torn records pinned to `H0`'s, normalized at a prefix's last state. -/
theorem scan_commit_le (H0 dH : List (WalOpG WalEnt)) (os : WalHist) (c : Nat)
    (hS : SavesLe c (H0.map WalOpG.toM)) (hpre : walNzH dH <+: walNzH H0)
    (hos : ∀ o ∈ os, tornRowPin dH H0 o) :
    uint.nat (walLastHS (dH.map WalOpG.toM ++ os)).Commit' ≤ c := by
  apply lastHS_le
  intro h es hm he
  rcases List.mem_append.1 hm with h1 | h2
  · obtain ⟨q, hq, hqe⟩ := List.mem_map.1 h1
    have hz : walZeroB q = false := by
      cases q with
      | save h' es' =>
        simp only [WalOpG.toM] at hqe
        injection hqe with e1 e2
        subst e1
        simp [walZeroB, he]
      | snap _ _ => cases hqe
      | drop _ => cases hqe
    have hq0 : q ∈ H0 := (List.mem_filter.1 (hpre.subset (List.mem_filter.2 ⟨hq, by simp [hz]⟩))).1
    exact hS h es (hqe ▸ List.mem_map_of_mem hq0) he
  · obtain ⟨-, A, q, B, rfl, -, hv⟩ := hos _ h2
    cases q with
    | save h' es' =>
      simp only [WalOpG.toM, normOp] at hv
      split at hv
      · simp only [walOpVse] at hv
        injection hv with e1 _
        subst e1
        exact lastHS_le c _ (fun h2 es2 hm2 he2 => hS h2 es2
          (by rw [List.map_append]; exact List.mem_append_left _ hm2) he2)
      · simp only [walOpVse] at hv
        injection hv with e1 _
        subst e1
        exact hS _ (es'.map WalEnt.toM)
          (List.mem_map_of_mem (f := WalOpG.toM) (List.mem_append_right A List.mem_cons_self)) he
    | snap m al => simp [WalOpG.toM, normOp, walOpVse] at hv
    | drop d => simp [WalOpG.toM, normOp, walOpVse] at hv

/-- **The extra step**: the scan's newest valid pair is at or below `H0`'s last commit, so (B') it is never a suffix
snapshot record (`walSnapsAbove`). -/
theorem scan_valid_le (H0 dH : List (WalOpG WalEnt)) (os : WalHist) (s : w64 × w64)
    (hm : walCommitMono (walSrvHist H0)) (hpre : walNzH dH <+: walNzH H0)
    (hos : ∀ o ∈ os, tornRowPin dH H0 o)
    (hs : walNewestPair (walValidSnaps (dH.map WalOpG.toM ++ os) 0) = some s) :
    uint.nat s.1 ≤ uint.nat (walLastHS (walSrvHist H0)).Commit' := by
  have hc := scan_commit_le H0 dH os _ (savesLe_toM H0 _ (save_le_last _ hm)) hpre hos
  have hmem := walNewestPair_mem hs
  unfold walValidSnaps at hmem
  rcases List.mem_append.1 hmem with h0 | h1
  · simp at h0; subst h0; simp
  · obtain ⟨o, -, ho⟩ := List.mem_filterMap.1 h1
    cases o with
    | snap m al =>
      dsimp only at ho
      split at ho
      · rename_i hle
        injection ho with e
        subst e
        exact Nat.le_trans hle hc
      · cases ho
    | save _ _ => cases ho
    | drop _ => cases ho

/-- codex-1's `pin_interval` (`born-glue-codex1/PinnedPrefix.lean`), its `hno` at the record only. -/
theorem pin_interval1 {H H0 : List (WalOpG WalEnt)} {n t : Nat}
    (hb : (walSrvHist H0).take n <+: walSrvHist H)
    {m : SnapshotMetadataM} {al : Bool}
    (hno : WalOpG.snap m al ∉ (walSrvHist H0).drop t)
    (hp : ∃ A q B, H0 = A ++ q :: B ∧ walNzH H <+: walNzH A ∧
      walOpVse (.snap m al) = walOpVse (normOp (walLastHS (A.map WalOpG.toM)) q.toM)) :
    WalOpG.snap m al ∈ ((walSrvHist H0).take t).drop n := by
  obtain ⟨A,q,B,rfl,hle,he⟩ := hp
  have hq : q = WalOpG.snap m al := by
    cases q with
    | save hs es =>
      simp only [WalOpG.toM, normOp] at he
      split at he <;> cases he
    | drop _ => cases he
    | snap m' al' =>
      have h : m = m' ∧ al = al' := by simpa [WalOpG.toM, normOp, walOpVse] using he
      rw [h.1,h.2]
  subst q
  have he' : walSrvHist (A ++ WalOpG.snap m al :: B) =
      walSrvHist A ++ WalOpG.snap m al :: walSrvHist B := by
    simp [walSrvHist, WalOpG.toM, walOpMapE]
  rw [he'] at hb hno ⊢
  have hlo : n ≤ (walSrvHist A).length := by
    apply Nat.le_of_not_gt
    intro hlt
    have hx : walSrvHist A ++ [WalOpG.snap m al] <+: walSrvHist H := by
      apply List.IsPrefix.trans _ hb
      rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hlt)]
      cases hx : n - (walSrvHist A).length with
      | zero => omega
      | succ r =>
        rw [List.take_succ_cons]
        exact ⟨(walSrvHist B).take r, by simp⟩
    obtain ⟨Z,hz⟩ := hx
    have hlen := hle.length_le
    have wc : ∀ X : List (WalOpG WalEnt), (walNz (walSrvHist X)).length = (walNzH X).length := by
      intro X
      induction X with
      | nil => rfl
      | cons o X ih =>
        unfold walNz walSrvHist walNzH at *
        have hw : walWrites (walOpMapE walEntUnwrap o.toM) = !walZeroB o := by
          cases o <;> simp [walWrites, walZeroB, hsEmptyP, WalOpG.toM, walOpMapE]
        simp only [List.map_cons, List.filter_cons, hw]
        split <;> simp only [List.length_cons, ih]
    rw [← wc H, ← wc A, ← hz] at hlen
    have hw : walWrites (.snap m al) = true := rfl
    simp only [walNz, List.filter_append, List.filter_cons, hw, ite_true, List.filter_nil, List.length_append,
      List.length_cons, List.length_nil] at hlen
    omega
  have hhi : (walSrvHist A).length < t := by
    apply Nat.lt_of_not_ge
    intro hc
    apply hno
    rw [List.drop_append_of_le_length hc]
    simp
  apply mem_drop_of_le hlo
  rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hhi), List.drop_left]
  cases hx : t - (walSrvHist A).length with
  | zero => omega
  | succ r => simp

/-- **`pin_interval` under B'**: a torn snapshot record valid in the scan is in the certified interval. -/
theorem pin_interval_B' (H0 dH : List (WalOpG WalEnt)) (os : WalHist) {n t : Nat}
    (hb : (walSrvHist H0).take n <+: walSrvHist dH)
    (hsa : walSnapsAbove ((walSrvHist H0).drop t) (walLastHS (walSrvHist H0)).Commit')
    (hm : walCommitMono (walSrvHist H0)) (hpre : walNzH dH <+: walNzH H0)
    (hos : ∀ o ∈ os, tornRowPin dH H0 o) (m : SnapshotMetadataM) (al : Bool) (hmo : WalOpG.snap m al ∈ os)
    (hs : walNewestPair (walValidSnaps (dH.map WalOpG.toM ++ os) 0) = some (m.Index', m.Term')) :
    WalOpG.snap m al ∈ ((walSrvHist H0).take t).drop n := by
  have hidx := scan_valid_le H0 dH os _ hm hpre hos hs
  obtain ⟨-, hp⟩ := hos _ hmo
  exact pin_interval1 hb (fun h => absurd (hsa m al h) (by simp only at hidx; omega)) hp

/-- (I-W) (iii) `tornScanR` with the pinned row and the store's record at the same area and at the scan's history. -/
def tornScanRP (γw : GName) (l : List (w64 × w64)) (s : w64 × w64) (cl : Cluster) (QF : GName → w64 → IProp GF) :
    IProp GF :=
  iprop(∃ (a : WalA GF) (d : WalDur) (H0 : List (WalOpG WalEnt)) (os : WalHist),
    walPreRecR a cl QF (walSrvHist d.H) ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     WalFs.walPreH a.dir H0) ∗
    ⌜(∃ m al, WalOpG.snap m al ∈ H0 ∧ (m.Index', m.Term') = s) ∧ d.cut = 0 ∧
      l = walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut ∧
      walNzH d.H <+: walNzH H0 ∧ ∀ o ∈ os, tornRowPin d.H H0 o⌝)

/-- (I-W; named interface, MOVED, producer: the pure torn lemma over the pinned row and the base relation) -/
abbrev tornPreCert.law : Prop :=
  ∀ (cl : Cluster) (QF : GName → w64 → IProp GF) (H0 : List (WalOpG WalEnt)) (d : WalDur) (os : WalHist)
    (l : List (w64 × w64)) (s : w64 × w64),
    walNewestPair l = some s →
    (∃ m al, WalOpG.snap m al ∈ H0 ∧ (m.Index', m.Term') = s) → d.cut = 0 →
    l = walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut →
    walNzH d.H <+: walNzH H0 → (∀ o ∈ os, tornRowPin d.H H0 o) →
    walPreCertsR cl QF (walSrvHist d.H) H0 ⊢ ∃ γf, SDK (QF γf) (uint.nat s.1)

theorem tornScanRP_cert (hP : tornPreCert.law (GF := GF)) (γw : GName) (l : List (w64 × w64)) (s : w64 × w64)
    (cl : Cluster) (QF : GName → w64 → IProp GF) (hs : walNewestPair l = some s) :
    tornScanRP γw l s cl QF ⊢ ∃ γf, SDK (QF γf) (uint.nat s.1) := by
  iunfold tornScanRP
  iintro ⟨%a, %d, %H0, %os, #Hrec, #Hp, %hf⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hf
  iunfold walPreRecR at Hrec
  ihave #Hc := Hrec $$ %H0 Hp
  iapply (hP cl QF H0 d os l s hs h1 h2 h3 h4 h5) $$ Hc

/-- (I-W; WAL lead 72) **The restart scan's torn witness gives the pinned row with the store's record**: `tornScanR`
carries `walPreRecR` at its area and history (from `walCodeRC`'s `storeRecR`), so `tornScanRP` is its projection. -/
theorem tornScanR_RP (γw : GName) (l : List (w64 × w64)) (s : w64 × w64) (cl : Cluster)
    (QF : GName → w64 → IProp GF) : tornScanR γw l s cl QF ⊢ tornScanRP γw l s cl QF := by
  iintro Ht
  iunfold tornScanR at Ht
  icases Ht with ⟨-, %a, %i, %Hs, %d, %H0, %os, -, -, #Hpr, #Hp, %hf, -⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  subst h2
  iunfold tornScanRP
  iexists a, d, H0, os
  iframe Hpr Hp
  ipureintro; exact ⟨h1, h3, h4, h5, h6⟩

/-- The torn snapshot record (codex-1's `pin_prefix_sdk`) under B'. -/
theorem tornSnap_sdk_B' (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (QF : GName → w64 → IProp GF)
    (γf : GName) (H0 dH : List (WalOpG WalEnt)) (os : WalHist) {n t : Nat}
    (hb : (walSrvHist H0).take n <+: walSrvHist dH)
    (hsa : walSnapsAbove ((walSrvHist H0).drop t) (walLastHS (walSrvHist H0)).Commit')
    (hm : walCommitMono (walSrvHist H0)) (hpre : walNzH dH <+: walNzH H0)
    (hos : ∀ o ∈ os, tornRowPin dH H0 o) (m : SnapshotMetadataM) (al : Bool) (hmo : WalOpG.snap m al ∈ os)
    (hs : walNewestPair (walValidSnaps (dH.map WalOpG.toM ++ os) 0) = some (m.Index', m.Term')) :
    walHistCertsKQ cl sl sd QF ((walSrvHist H0).take t) n ∗ □ (∀ j, sd j -∗ QF γf j) ⊢
      SDK (QF γf) (uint.nat m.Index') := by
  iintro ⟨#Hcert, #Hconv⟩
  iunfold walHistCertsKQ at Hcert
  icases Hcert with ⟨%σ, %k, %hk, -, #Htail, -, -, -⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1
    (mem_drop_of_le hk.1 (pin_interval_B' H0 dH os hb hsa hm hpre hos m al hmo hs))
  iunfold walHistCerts at Htail
  ihave #Hv := BigSepL.bigSepL_lookup (Φ := fun _ (o : WalOp) => walOpCert (GF := GF) cl sd o) hi $$ Htail
  iunfold walOpCert at Hv
  icases Hv with ⟨-, #Hd⟩
  iunfold SDK; iright; iexists m.Index'
  isplitr
  · ipureintro; rfl
  imodintro; iapply Hconv $$ Hd

end scan

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

