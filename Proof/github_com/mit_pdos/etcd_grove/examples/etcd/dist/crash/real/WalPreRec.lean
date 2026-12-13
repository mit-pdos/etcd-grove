/- Lean-first (no Rocq counterpart).

**The cross-generation record of a WAL area** (I-W; WI-2 (c), ported from WAL lead 7's scratch v2, #92 7673834306 /
7673914512; rulings 1-4 of 7673712634). A WAL area's generation names, for its directory, the pre-crash history `H0`
its old tail may hold past its own (`walPreH`); the record `walPreRecR a cl QF Hc` says every such history is
certified as raft's owner held it at the crash of the generation that wrote it (`walPreCertsAt`: `walHistCertsK` from
a base `n`, `(walSrvHist H0).take n` a prefix of the at-rest history `Hc`), its certificates converted to the member's
cross-generation form `QF γf` at that generation's floor name `γf`.

- `walPreCertsR_nil`, `walPreCertsR_mono`, `walPreRecR_mono`: the empty history; the record is upward closed in `Hc`.
- `walHistH_preCrash`: `walPreH_crash` inside `walHistH`.
- `walU_lentImg_restP`, `walKeep_crashK_imgP`: the post-handoff crash keeping the record (`walKeep_crashK_img` at
  `RestW := walRestWR`, the at-rest WAL with its record), additive beside `real/WalKeepImg.lean`'s.
- `tornScanRP`, `tornScanRP_cert`: the torn scan with codex-1's pinned row (`tornRowPin`, #92 7673269864) and the
  record, certified through the named interface `tornPreCert.law` (MOVED; producer: the pure torn lemma).

Not yet produced: the store's record (a persistent conjunct beside `storeInvR`, ruling 3), `walPreKeepR` at the
handoff, `storeR_crash`'s pre-handoff arms building the record (ruling 1). Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepImg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepRVse
import all Proof.go_etcd_io.etcd.server.v3.storage.WalRecsH

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (walNz walNz_prefix WalAbs walAbsOfHist walAbsOfHist_cons walReadsOf walHistH_crashK
  walKeep_crashK raftProtoX_of_crashW SDK walLentAt)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-W; WAL lead 16, B') **The suffix's snapshot records are above the commit `c`**: with `c` a history's last commit
and its commits monotone, no read of the history finds them valid. -/
def walSnapsAbove (B : WalHist) (c : w64) : Prop :=
  ∀ m al, WalOpG.snap m al ∈ B → uint.nat c < uint.nat m.Index'

/-- A snapshot record at or below the commit is in the prefix the suffix's condition leaves out. -/
theorem walSnapsAbove_inPrefix (I : WalHist) (t : Nat) (c : w64) (h : walSnapsAbove (I.drop t) c)
    (m : SnapshotMetadataM) (al : Bool) (hm : WalOpG.snap m al ∈ I) (hle : uint.nat m.Index' ≤ uint.nat c) :
    WalOpG.snap m al ∈ I.take t := by
  rw [← List.take_append_drop t I] at hm
  rcases List.mem_append.1 hm with h1 | h2
  · exact h1
  · exact absurd (h m al h2) (by omega)

/-- (I-W) **A pre-crash history's certificates, across generations**: what raft's owner held of the history `H0` at the
crash of the generation that wrote it (`walHistCertsK` from a base `n`, at that generation's hook `sd` and snapshot
location `sl`, of a prefix `take t` of it; its saved commits monotone), with that generation's certificates converted to
the member's cross-generation form `QF γf`. (WAL lead 16, B': ruling "A + B" of #92 7675313864) The suffix past `t`
holds no snapshot record a read of `H0` can find valid (`walSnapsAbove` the last commit): a drop record written before
its sync, or catch-up's snapshot record synced before its `Save`, needs no certificate. Generation-free (no `WalGS`), so a
later crash re-carries it unchanged. -/
def walPreCertsAt (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) (H0 : List (WalOpG WalEnt)) :
    IProp GF :=
  iprop(∃ (γf : GName) (sl : Option GName) (sd : w64 → IProp GF) (n t : Nat),
    walHistCertsK cl sl sd ((walSrvHist H0).take t) n ∗
    ⌜walCommitMono (walSrvHist H0) ∧ n ≤ t ∧ t ≤ (walSrvHist H0).length ∧ (walSrvHist H0).take n <+: Hc ∧
      walSnapsAbove ((walSrvHist H0).drop t) (walLastHS (walSrvHist H0)).Commit'⌝ ∗
    □ (∀ j, sd j -∗ QF γf j) ∗ □ (∀ γd j, ⌜sl = some γd⌝ -∗ snapSaved γd j -∗ QF γf j))

instance walPreCertsAt_persistent (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist)
    (H0 : List (WalOpG WalEnt)) : Persistent (walPreCertsAt cl QF Hc H0) := by
  unfold walPreCertsAt; infer_instance

/-- (I-W) The same, at the generation that wrote `H0` (its `HeapGS`, existential: the record is generation-free). -/
def walPreCertsR (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) (H0 : List (WalOpG WalEnt)) :
    IProp GF :=
  iprop(∃ hG0 : HeapGS HasLC.hasLC GF, □ walPreCertsAt (hG := hG0) cl QF Hc H0)

instance walPreCertsR_persistent (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist)
    (H0 : List (WalOpG WalEnt)) : Persistent (walPreCertsR cl QF Hc H0) := by
  unfold walPreCertsR; infer_instance

/-- (I-W) **The cross-generation record of a WAL area** (ruling 2 of #92 7673056834): every pre-crash history the
area's generation names for its directory (`walPreH`) is certified (`walPreCertsR`). -/
def walPreRecR (a : WalA GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(□ ∀ H0, WalFs.walPreH a.dir H0 -∗ walPreCertsR cl QF Hc H0)

instance walPreRecR_persistent (a : WalA GF) (cl : Cluster) (QF : GName → w64 → IProp GF) (Hc : WalHist) :
    Persistent (walPreRecR a cl QF Hc) := by
  unfold walPreRecR; infer_instance

/-- (I-W; WAL lead 16, ruling A of #92 7675313864, at no snapshot location) **The dangling snapshot records of the
history `Hc` are valid** (`walDanglingValid` at `none`: valid in the cluster, nothing about saved files), at the
generation that knew it (existential, as `walPreCertsR`: generation-free). What the pre-handoff crash's certificates of
`Hc` need at a base at its end (`walPreCertsAt`'s `sl` is its own). Not at the member's location: catch-up's snapshot
record has no saved file (its index is the backend's: `srvSnapSd`'s floor arm). -/
def walDangR (cl : Cluster) (Hc : WalHist) : IProp GF :=
  iprop(∃ hG0 : HeapGS HasLC.hasLC GF, □ walDanglingValid (hG := hG0) cl none Hc)

instance walDangR_persistent (cl : Cluster) (Hc : WalHist) : Persistent (walDangR (GF := GF) cl Hc) := by
  unfold walDangR; infer_instance

/-- At any snapshot location, forgetting the saved files. -/
theorem walDangR_of (cl : Cluster) (sl : Option GName) (Hc : WalHist) :
    walDanglingValid (GF := GF) cl sl Hc ⊢ walDangR cl Hc := by
  iintro #H
  iunfold walDangR
  iexists hG
  imodintro
  iunfold walDanglingValid at H
  iunfold walDanglingValid
  imodintro
  iintro %m %al %hm
  icases H $$ %m %al %hm with ⟨#Hv, -⟩
  iframe Hv
  iintro %γd %h; cases h

theorem walPreCertsR_nil (cl : Cluster) (QF : GName → w64 → IProp GF) (γf : GName) (Hc : WalHist) :
    ⊢ walPreCertsR (GF := GF) cl QF Hc [] := by
  iunfold walPreCertsR
  iexists hG
  imodintro
  iunfold walPreCertsAt
  iexists γf, none, (fun _ => iprop(False)), 0, 0
  have hn : walSrvHist ([] : List (WalOpG WalEnt)) = [] := rfl
  rw [hn, List.take_zero]
  ihave #Hc := walSnapCert_fresh (GF := GF) cl
  isplitl
  · iapply walHistCertsK_alloc cl none (fun _ => iprop(False)) [] walFresh histReads_fresh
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
  iintro ⟨%hG0, #Hc⟩
  iexists hG0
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

/-- (I-W) What the lent residue keeps of the record (persistent): the old generation's record at the area, and the
conversions of its hook and snapshot location to the cross-generation form. -/
def walPreKeepR (h : WalH GF) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (QF : GName → w64 → IProp GF) :
    IProp GF :=
  letI := h.ext; letI := h.semOk; letI := h.has
  iprop((∃ Hc : WalHist, walPreRecR h.toWalA γn.cl QF Hc ∗ walHistLb h Hc ∗
      WalFs.walSyncedLb (W := h.W) h.dir h.γ.inc Hc.length) ∗
    ∃ γf : GName, □ (∀ j, νk.sd j -∗ QF γf j) ∗
      □ (∀ γd j, ⌜γn.snapLoc id = some γd⌝ -∗ snapSaved γd j -∗ QF γf j))

instance walPreKeepR_persistent (h : WalH GF) (γn : SrvRaft) (id : w64) (νk : WalNamesK GF)
    (QF : GName → w64 → IProp GF) : Persistent (walPreKeepR h γn id νk QF) := by
  unfold walPreKeepR; infer_instance

/-- (I-W) **`WalU.walRestRep` with its history named** (`Hc`, the at-rest history the area's record is stated at): the
saved arm's files at `Hc`; the blank arm's disk at a history whose server records are `Hc`, or (G1, ledger W45
Addendum 9) the torn blank arm's closed files at `Hc` (`walFilesZ` with its history named: nothing written); `.none` at
`Hc = []`. Forgetting `Hc` gives `walRestRep` (`walRestRepH_rep`). -/
def walRestRepH (a : WalA GF) (Hc : WalHist) : WalAbs → IProp GF
  | .none => iprop(Perennial.EtcdGrove.Robust.walNoneT a ∗ ⌜Hc = []⌝)
  | .made md [] m => letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
      iprop(⌜m = 0⌝ ∗ ((∃ (i : Nat) (d : WalDur), WalFs.walDiskAtI a.dir i d ∗ WalFs.walCleanI a.dir i ∗
        WalFs.walNamed a.dir i ∗ ⌜walNoSaveD d ∧ d.metadata = md ∧ walSrvHist d.H = Hc⌝) ∨
        (∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ Hc false ∗
          ⌜walNz Hc = [] ∧ md = walMetaEnc id cid⌝)))
  | .made md (c :: H) m =>
      iprop(∃ (i : Nat) (σ : StorContents) (id cid : w64), walFilesK a id cid i σ Hc false ∗
        ⌜md = walMetaEnc id cid ∧ m = (walNz Hc).length ∧ c :: H = walReadsOf Hc⌝)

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
    icases Hr with (⟨%i, %d, Hd, Hc, Hn, %hd⟩ | ⟨%i, %σ, %id, %cid, Hf, %hz⟩)
    · ileft
      iexists i, d
      iframe Hd Hc Hn
      ipureintro; exact ⟨hd.1, hd.2.1⟩
    · iright
      iexists i, σ, id, cid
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

/-- (I-W) **The restart store's cross-generation record** (ruling 3 of #92 7673712634; WAL lead 10): the record of the
store's area `a` at the store's history at rest (`histAtR γw Hs0`, `histRecR`'s), fixed at the store's allocation
(`storeR_allocW33R`). A persistent conjunct beside `storeInvR`: it records no state that changes. (WAL lead 16, ruling A
of #92 7675313864) And the history at rest's dangling snapshot records valid (`walDangR`, carried from the crash that left
the WAL at rest: `walRestWR`), for the pre-handoff crash's certificates of `Hs0`. -/
def storeRecR (a : WalA GF) (γw : GName) (cl : Cluster) (QF : GName → w64 → IProp GF) : IProp GF :=
  iprop(∃ Hs0 : WalHist, histAtR γw Hs0 ∗ walPreRecR a cl QF Hs0 ∗ walDangR cl Hs0)

instance storeRecR_persistent (a : WalA GF) (γw : GName) (cl : Cluster) (QF : GName → w64 → IProp GF) :
    Persistent (storeRecR a γw cl QF) := by
  unfold storeRecR; infer_instance

include sem wal_sem in
/-- (I-W) **`storeR_allocW33` from the at-rest WAL with its record** (`walRestWR`'s parts at the ambient generation):
`storeR_allocW33At` at the record's area and history, and the store's record `storeRecR` (ruling 3). -/
theorem storeR_allocW33R (ℓ : WalU.WalLoc) (a : WalA GF) (Hc : WalHist) (cl : Cluster) (id : w64)
    (sd : w64 → IProp GF) (QF : GName → w64 → IProp GF) (γd γf : GName) (w : WalAbs)
    (S : RaftState) (σ : StorContents) (C : List LogEntry) (A : List Nat) (E : CoPset) (hs : walSavedAbs w)
    (hσ : w.contents? = some σ) (hb : savedBootR cl id w)
    (hW : Perennial.EtcdGrove.Skel.Model.WOk (P := skelP) C (walOf w) A) (γb : GName) (x : CrashNames) :
    ⊢ monoNatAuthOwn γb 1 σ.commit -∗ WalU.walAreaRest (GF := GF) a ℓ -∗ walRestRepH a Hc w -∗
      walPreRecR a cl QF Hc -∗ walDangR cl Hc -∗ skelClb (GF := GF) cl C -∗
      (□ ∀ j, ⌜j ∈ A⌝ → Perennial.EtcdGrove.Robust.SDK sd j) -∗ raftState cl id S -∗
      □ wal.crashImageR (GF := GF) cl S σ ={E}=∗
      ∃ (γw : GName), storeBindR γw γb x ∗ walAbsU (GF := GF) γw (1 : Qp).half w ∗ WalU.walHandedU γw ∗
        token (GF := GF) (WalU.auxOf γw).1 ∗ sdAtR γw γd γf ∗ storeInvR a γw cl id sd sloc ∗ WalU.walAreaKeepU ℓ a ∗
        walAreaFreshAK a ℓ.dir ∗ allocPendR γw (1 : Qp).half ∗ storeRecR a γw cl QF ∗ ∃ i : Nat,
          ghostVar (GF := GF) (WalU.auxOf γw).2.1 (1 : Qp).half ((i, none) : PinR) ∗ histSR γw Hc S ∗
          tornAtR γw a i ∗ ⌜∃ md, w = walAbsOfHist md Hc Hc.length⌝ := by
  iintro Hb Har Hrep #Hrec #Hdg #HC #HA HS #Hci
  icases walRestRepH_at a Hc w hs $$ Hrep with ⟨%i, Hrep⟩
  imod storeR_allocW33At ℓ a i Hc cl id sd γd γf w S σ C A E hs hσ hb hW γb x $$ Hb Har Hrep HC HA HS Hci with
    ⟨%γw, Hbind, Hw, Hh, Htk, Hsd, Hinv, Hkeep, Hfr, Hpend, Hpin, #Hhist, Htorn, %hwa⟩
  imodintro
  iexists γw
  iframe Hbind Hw Hh Htk Hsd Hinv Hkeep Hfr Hpend
  isplitr [Hpin Htorn]
  · iunfold storeRecR
    iexists Hc
    iframe Hrec Hdg
    iapply histSR_histAtR γw Hc S $$ Hhist
  iexists i
  iframe Hpin Hhist Htorn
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
snapshots, in the member's cross-generation form `QF` at one floor name `γf`. Persistent; a member fact (its producer is
the member's `QF`). -/
def walPreConvR (sd : w64 → IProp GF) (sloc : Option GName) (QF : GName → w64 → IProp GF) : IProp GF :=
  iprop(∃ γf : GName, □ (∀ j, sd j -∗ QF γf j) ∗ □ (∀ γd j, ⌜sloc = some γd⌝ -∗ snapSaved γd j -∗ QF γf j))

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
    icases Hcv with ⟨%γf, #H1, #H2⟩
    iexists γf
    iframe H1 H2

end defs

section img
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-W) **`WalU.walRestW` with the record**: the at-rest WAL with its cross-generation record at the same area, at the
representation's own history; (WAL lead 16, ruling A of #92 7675313864) and that history's dangling snapshot records
valid (`walDangR`; the post-handoff crash has it from raft's owner's certificates: `walHistCertsK_dangling`). -/
def walRestWR (L' : GooseLocalGS GF) (ℓ : WalU.WalLoc) (cl : Cluster) (QF : GName → w64 → IProp GF) (w : WalAbs) :
    IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L'⟩
  iprop(∃ (a : WalA GF) (Hc : WalHist), WalU.walAreaRest a ℓ ∗ walRestRepH a Hc w ∗ walPreRecR a cl QF Hc ∗
    walDangR cl Hc)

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
  icases Hkeep with ⟨⟨%Hc, #Hold, #HcLb, #HcSy⟩, %γf, #Hsd, #Hsl⟩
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
  ihave #Hdg := walDangR_of (GF := GF) γn.cl (γn.snapLoc id) (Hs.take j) $$ Hdg0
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
        iexists hG
        imodintro
        iunfold walPreCertsAt
        iexists γf, γn.snapLoc id, νk.sd, n, Hs.length
        rw [hs, List.take_length]
        iframe Hhc Hsd Hsl
        ipureintro
        refine ⟨hfz.2.1, hfz.2.2.1, Nat.le_refl _, ?_, fun m al h => by simp at h⟩
        have e2 : Hs.take n = (Hs.take j).take n := by rw [List.take_take]; congr 1; omega
        rw [e2]; exact List.take_prefix _ _
      · iapply walPreCertsR_nil _ _ γf
    · iunfold walPreRecR at Hold
      iapply walPreCertsR_mono γn.cl QF Hc (Hs.take j) hcj H0
      iapply Hold $$ %H0 Ho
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
    · iframe Hrec Hdg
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
    walKeep_crash.spec (skelK (GF := GF) γn.cl) (SDK νk.sd) WLb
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

end img

section scan
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
open WalKeepR WalEnc WalFs

/-- (I-W) codex-1's pinned torn row (#92 7673269864): a torn record `o` is a record `q` of the pre-crash history
`H0` past a prefix `A` that covers the scan's non-empty records, normalized at `A`'s last hard state. -/
def tornRowPin (H : List (WalOpG WalEnt)) (H0 : List (WalOpG WalEnt)) (o : WalOp) : Prop :=
  TornOp o ∧ ∃ A q B, H0 = A ++ q :: B ∧ walNzH H <+: walNzH A ∧
    walOpVse o = walOpVse (normOp (walLastHS (A.map WalOpG.toM)) q.toM)

/-- (I-W) (iii) `tornScanR` with the pinned row and the store's record at the same area and at the scan's history. -/
def tornScanRP (γw : GName) (l : List (w64 × w64)) (s : w64 × w64) (cl : Cluster) (QF : GName → w64 → IProp GF) :
    IProp GF :=
  iprop(∃ (a : WalA GF) (d : WalDur) (H0 : List (WalOpG WalEnt)) (os : WalHist),
    walPreRecR a cl QF (walSrvHist d.H) ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     WalFs.walPreH a.dir H0) ∗
    ⌜(∃ m al, WalOpG.snap m al ∈ H0 ∧ (m.Index', m.Term') = s) ∧ d.cut = 0 ∧
      l = walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut ∧
      (os = [] ∨ walNzH d.H <+: walNzH H0) ∧ ∀ o ∈ os, tornRowPin d.H H0 o⌝)

/-- (I-W; named interface, MOVED, producer: the pure torn lemma over the pinned row and the base relation) -/
abbrev tornPreCert.law : Prop :=
  ∀ (cl : Cluster) (QF : GName → w64 → IProp GF) (H0 : List (WalOpG WalEnt)) (d : WalDur) (os : WalHist)
    (l : List (w64 × w64)) (s : w64 × w64),
    walNewestPair l = some s →
    (∃ m al, WalOpG.snap m al ∈ H0 ∧ (m.Index', m.Term') = s) → d.cut = 0 →
    l = walValidSnaps (d.H.map WalOpG.toM ++ os) d.cut →
    (os = [] ∨ walNzH d.H <+: walNzH H0) → (∀ o ∈ os, tornRowPin d.H H0 o) →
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

end scan

end Perennial.EtcdGrove.etcd_dist.Skel.WalKeepR

