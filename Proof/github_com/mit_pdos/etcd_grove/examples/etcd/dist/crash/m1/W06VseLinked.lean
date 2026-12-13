/- Lean-first (no Rocq counterpart).

**W06's VSE adapter** (I-W, I-S; W06 C1.1/C1.2, zeldovich-4's W06 adapter lead, 2026-12-13; codex-1 #92
7678098866): the abstract scan contract `wal.ValidSnapshotEntries.specVse` that agy-1's `recoverSnapshot.wp_proofVse`
takes, from the restart walk's WAL scan `walR.ValidSnapshotEntries.spec`, with the scan's pre at the **actual**
`fileutil.Exist` result: `WPre b := (W.sdAt ∗ R.CodeW) ∗ XE b`, `XE` the data owner's evidence of `Exist`'s result
(`bootstrapBackend.specVse`'s `Exist` triple returns it).

* `walR.ValidSnapshotEntries.specAt R W cfg B`: `walR.ValidSnapshotEntries.spec`'s triple at a backend view `B m`
  in place of the opened backend's boot-window meta reads; `walR.ValidSnapshotEntries.spec` is it at those reads
  (`walR_spec_eq_specAt`, `rfl`).
* `vse_post_of_walR`: the scan's post converted (records `recR` to `walSnapsAt`, `snapsR` to `newestR` by
  `newestR_of_snaps`, the newest pair's `SD` to `Tk`, a torn bound `s.1 ≤ m` to `s.1 ≤ γA.m0.1` at `m ≤ γA.m0.1`).
* `vse_of_walR`: the adapter. The backend-present arm calls the scan at the opened backend's index with its
  `bootMetaAt`; the absent arm calls it at `m = 0` with the evidence `XE false` (`hA`: the actual absence and its zero
  floor, a named WAL interface; never derived from `m = 0`).
* `vse_absent_none`: `hA` at `XE false = False` (a caller whose `Exist` evidence says the backend exists).
* `X04.w06_vse`: at the member's restart image (`seamWI`, `member`), `Tk` codex-1's (`SDK srvSnapSd ∨ snapSaved`),
  `XE b := ⌜b = true⌝`, from `restart_wal_vse` (over `restartTornScan.law`): the scan for W06's `hBackend`, with no
  other premise.
* (C3.5, codex-1 #92 7679359049) `walR.ValidSnapshotEntries.specAtNE`/`specNE`: the scan with no empty arm (every
  successful scan has a newest pair); `vse_postNE_of_walR`, `vse_of_walRNE`, `vse_absentNE_none`, `X04.w06_vseNE`:
  the adapter at `PostEmpty := False`, the zero pair kept (`recoveredSnapShape` needs `some`), over the member's
  `specNE` (`hNE`, the wal-vse owner's: `walNewestPair_none`, `walValidSnaps_zero_ne_nil` through `scanResultR`).

Linking tier (it takes `restart_wal_vse`, and the contract is declared beside agy-1's proofs). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.BornRestartWalFwLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootstrapBackendVse

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section adapter
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.wal.walpb.Assumptions]

/-- (I-W, I-S) **The restart walk's WAL scan at a backend view `B m`** (W06 C1.1): `walR.ValidSnapshotEntries.spec`'s
triple with `B m` in place of the opened backend's boot-window meta reads at `m`. The torn arm's bound `s.1 ≤ m` is
the producer's to prove from `B m`. -/
abbrev walR.ValidSnapshotEntries.specAt (R : ImgR GF) (W : RestartWI GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (B : w64 → IProp GF) : Prop :=
  ∀ (γw γd γf : GName) (m : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      W.sdAt γw γd γf ∗ R.CodeW hG.goose_localGS γw γf ∗ B m }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); R.CodeW hG.goose_localGS γw γf ∗
      (⌜err ≠ GoInterface.nil⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
          ∃ l : List (w64 × w64), □ (W.snapsR γw l ∨ W.tornR γw) ∗
          ([∗list] p; it ∈ ps; l, W.recR γw p it.1 it.2) ∗
          (⌜walNewestPair l = none⌝ ∨
            ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
              (□ R.SD hG.goose_localGS γd γf (uint.nat s.1) ∨
               □ W.tornR γw ∗ ⌜uint.nat s.1 ≤ uint.nat m⌝))) }}

/-- (I-W, I-S) `walR.ValidSnapshotEntries.spec` is `specAt` at the opened backend's boot-window meta reads. -/
theorem walR_spec_eq_specAt (R : ImgR GF) (W : RestartWI GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    walR.ValidSnapshotEntries.spec R W cfg =
      walR.ValidSnapshotEntries.specAt R W cfg (fun m =>
        iprop(□ (∃ (γA : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc) (be : GoInterface),
          ⌜γA.m0.1 = m⌝ ∗ bootMetaAt γA γB P bl be))) := rfl

/-- (I-W, I-S) **The scan's post, converted to `specVse`'s** at a newest-pair bound `n ≤ γA.m0.1`: the records to
`walSnapsAt` (`hrec`), the empty scan's `snapsR` to `PostEmpty`, the newest pair's `snapsR` to `newestR`
(`newestR_of_snaps`), its `SD` to `Tk` (`hTk`), and a torn bound by `n` to one by `γA.m0.1`. -/
theorem vse_post_of_walR (R : ImgR GF) (W : RestartWI GF) (γw γd γf : GName) (Tk : w64 → IProp GF)
    (hrec : ∀ (p : Loc) (j t : w64), W.recR γw p j t ⊢ walSnapIdTerm p (j, t))
    (hTk : ∀ j : w64, R.SD hG.goose_localGS γd γf (uint.nat j) ⊢ Tk j)
    (n : Nat) (γA : ApplyNames) (hm : n ≤ uint.nat γA.m0.1) (sl : GoSlice) (err : GoInterface) :
    (⌜¬ err = GoInterface.nil⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
          ∃ l : List (w64 × w64), □ (W.snapsR γw l ∨ W.tornR γw) ∗
          ([∗list] p; it ∈ ps; l, W.recR γw p it.1 it.2) ∗
          (⌜walNewestPair l = none⌝ ∨
            ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
              (□ R.SD hG.goose_localGS γd γf (uint.nat s.1) ∨
               □ W.tornR γw ∗ ⌜uint.nat s.1 ≤ n⌝))) ⊢
      (⌜err ≠ GoInterface.nil⌝ ∨
        ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
          ((⌜snaps = []⌝ ∗ iprop(□ (W.snapsR γw [] ∨ W.tornR γw))) ∨
           ∃ s : w64 × w64, ⌜snaps ≠ [] ∧ walNewestPair snaps = some s⌝ ∗
             iprop(□ (W.newestR γw s ∨ W.tornR γw)) ∗
             (Tk s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝))) := by
  iintro (%he | ⟨%he, %ps, Hsl, %l, #Hsn, Hrec, Hnw⟩)
  · ileft; ipureintro; exact he
  iright
  iexists ps, l
  iframe Hsl
  isplitl [Hrec]
  · iunfold walSnapsAt
    iapply (BigSepL2.bigSepL2_mono (fun _ _ => hrec _ _ _)) $$ Hrec
  icases Hnw with (%hn | ⟨%s, %hs, Hc⟩)
  · ileft
    have hl : l = [] := walNewestPair_none.1 hn
    subst hl
    isplitr
    · ipureintro; rfl
    iexact Hsn
  iright
  iexists s
  have hne : l ≠ [] := by
    intro h; subst h; simp [walNewestPair] at hs
  isplitr
  · ipureintro; exact ⟨hne, hs⟩
  isplitr
  · icases Hsn with (#Hs | #Ht)
    · imodintro; ileft
      iapply (W.newestR_of_snaps γw l s (Or.inl ⟨hne, hs.symm⟩))
      iexact Hs
    · imodintro; iright; iexact Ht
  icases Hc with (#Hsd | ⟨-, %hle⟩)
  · ileft; iapply (hTk s.1); iexact Hsd
  · iright; ipureintro
    have h1 : uint.nat s.1 ≤ uint.nat γA.m0.1 := Nat.le_trans hle hm
    word

/-- (I-W, I-S) **The W06 VSE adapter** (W06 C1.1/C1.2; see the module docstring): `specVse` at the scan's pre
`(W.sdAt ∗ R.CodeW) ∗ XE b`, from the restart walk's scan with a backend (`hP`, at the opened backend's index and its
`bootMetaAt`) and without one (`hA`, at `m = 0` and the evidence `XE false` of the actual absence). -/
theorem vse_of_walR (R : ImgR GF) (W : RestartWI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (XE : Bool → IProp GF) (Tk : w64 → IProp GF) (γw γd γf : GName)
    (hP : walR.ValidSnapshotEntries.spec R W cfg)
    (hA : walR.ValidSnapshotEntries.specAt R W cfg (fun m => iprop(⌜m = W64 0⌝ ∗ XE false)))
    (hrec : ∀ (p : Loc) (j t : w64), W.recR γw p j t ⊢ walSnapIdTerm p (j, t))
    (hTk : ∀ j : w64, R.SD hG.goose_localGS γd γf (uint.nat j) ⊢ Tk j) :
    Perennial.EtcdGrove.wal.ValidSnapshotEntries.specVse (GF := GF) (hG := hG) cfg
      (fun b => iprop((W.sdAt γw γd γf ∗ R.CodeW hG.goose_localGS γw γf) ∗ XE b))
      (R.CodeW hG.goose_localGS γw γf) iprop(□ (W.snapsR γw [] ∨ W.tornR γw))
      (fun s => iprop(□ (W.newestR γw s ∨ W.tornR γw))) Tk := by
  intro beExist γA γB P bl be hbe
  cases beExist with
  | false =>
    have hA0 := hA γw γd γf (W64 0)
    simp only at hA0
    iintro %Φ ⟨#Hpkg, #Hz, ⟨⟨Hsd, Hc⟩, HX⟩, -⟩ HΦ
    wp_apply hA0 $$ [Hsd Hc HX] as %sl %err ⟨Hc, Hr⟩
    · iframe Hsd Hc HX
      try iframe #
      try (ipureintro; rfl)
    iapply HΦ
    iframe Hc
    iapply (vse_post_of_walR R W γw γd γf Tk hrec hTk 0 γA (Nat.zero_le _) sl err)
    iexact Hr
  | true =>
    simp only [↓reduceIte]
    iintro %Φ ⟨#Hpkg, #Hz, ⟨⟨Hsd, Hc⟩, -⟩, #HM⟩ HΦ
    wp_apply (hP γw γd γf γA.m0.1) $$ [Hsd Hc] as %sl %err ⟨Hc, Hr⟩
    · iframe Hsd Hc
      try iframe #
      try (imodintro; iexists γA, γB, P, bl, be; iframe HM)
      try (ipureintro; rfl)
    iapply HΦ
    iframe Hc
    iapply (vse_post_of_walR R W γw γd γf Tk hrec hTk (uint.nat γA.m0.1) γA (Nat.le_refl _) sl err)
    iexact Hr

/-- (I-W, I-S) The absent arm is vacuous when the `Exist` evidence at `false` is `False` (`XE b := ⌜b = true⌝`: the
caller's store has its backend). -/
theorem vse_absent_none (R : ImgR GF) (W : RestartWI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    walR.ValidSnapshotEntries.specAt R W cfg (fun m => iprop(⌜m = W64 0⌝ ∗ ⌜(false : Bool) = true⌝)) := by
  intro γw γd γf m
  iintro %Φ ⟨-, -, -, -, -, %hf⟩ -
  exact absurd hf (by decide)

/-- (I-W, I-S) **The restart walk's WAL scan at a backend view `B m`, with a non-empty scan** (W06 C3.5, codex-1 #92
7679359049): `specAt`'s triple without its `walNewestPair l = none` arm. Every successful scan has a newest pair:
`walValidSnaps H 0 ≠ []` (`walValidSnaps_zero_ne_nil`) at a valid scan, and at a torn one at `d.cut = 0` of the
extended history (`WalKeepRVse`'s none arms are impossible, by `walNewestPair_none`). Named WAL interface; producer:
the wal-vse owner, through `scanResultR` and the member's `restart_wal_vse`. -/
abbrev walR.ValidSnapshotEntries.specAtNE (R : ImgR GF) (W : RestartWI GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (B : w64 → IProp GF) : Prop :=
  ∀ (γw γd γf : GName) (m : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ zapLoggerOk cfg.Logger' ∗
      W.sdAt γw γd γf ∗ R.CodeW hG.goose_localGS γw γf ∗ B m }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.ValidSnapshotEntries)) (Val #cfg.Logger'))
      (Val #cfg.DedicatedWALDir'))
  {{ (sl : GoSlice) (err : GoInterface), RET (PairV #sl #err); R.CodeW hG.goose_localGS γw γf ∗
      (⌜err ≠ GoInterface.nil⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
          ∃ l : List (w64 × w64), □ (W.snapsR γw l ∨ W.tornR γw) ∗
          ([∗list] p; it ∈ ps; l, W.recR γw p it.1 it.2) ∗
          ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
            (□ R.SD hG.goose_localGS γd γf (uint.nat s.1) ∨
             □ W.tornR γw ∗ ⌜uint.nat s.1 ≤ uint.nat m⌝)) }}

/-- (I-W, I-S) `walR.ValidSnapshotEntries.spec` with a non-empty scan: `specAtNE` at the opened backend's
boot-window meta reads (the proposed restatement of `walR.ValidSnapshotEntries.spec`, its none arm dropped). -/
abbrev walR.ValidSnapshotEntries.specNE (R : ImgR GF) (W : RestartWI GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  walR.ValidSnapshotEntries.specAtNE R W cfg (fun m =>
    iprop(□ (∃ (γA : ApplyNames) (γB : backend.BNames) (P : backend.BParams) (bl : Loc) (be : GoInterface),
      ⌜γA.m0.1 = m⌝ ∗ bootMetaAt γA γB P bl be)))

/-- (I-W, I-S) The non-empty scan's post converted to `specVse`'s at `PostEmpty := False`: the list is never empty,
the zero pair is kept as the newest pair the scan returns (`recoveredSnapShape`'s `some`). -/
theorem vse_postNE_of_walR (R : ImgR GF) (W : RestartWI GF) (γw γd γf : GName) (Tk : w64 → IProp GF)
    (hrec : ∀ (p : Loc) (j t : w64), W.recR γw p j t ⊢ walSnapIdTerm p (j, t))
    (hTk : ∀ j : w64, R.SD hG.goose_localGS γd γf (uint.nat j) ⊢ Tk j)
    (n : Nat) (γA : ApplyNames) (hm : n ≤ uint.nat γA.m0.1) (sl : GoSlice) (err : GoInterface) :
    (⌜¬ err = GoInterface.nil⌝ ∨
        ⌜err = GoInterface.nil⌝ ∗ ∃ ps : List Loc, sl ↦*□ ps ∗
          ∃ l : List (w64 × w64), □ (W.snapsR γw l ∨ W.tornR γw) ∗
          ([∗list] p; it ∈ ps; l, W.recR γw p it.1 it.2) ∗
          ∃ s : w64 × w64, ⌜walNewestPair l = some s⌝ ∗
            (□ R.SD hG.goose_localGS γd γf (uint.nat s.1) ∨
             □ W.tornR γw ∗ ⌜uint.nat s.1 ≤ n⌝)) ⊢
      (⌜err ≠ GoInterface.nil⌝ ∨
        ∃ (ps : List Loc) (snaps : List (w64 × w64)), sl ↦*□ ps ∗ walSnapsAt ps snaps ∗
          ((⌜snaps = []⌝ ∗ iprop(False)) ∨
           ∃ s : w64 × w64, ⌜snaps ≠ [] ∧ walNewestPair snaps = some s⌝ ∗
             iprop(□ (W.newestR γw s ∨ W.tornR γw)) ∗
             (Tk s.1 ∨ ⌜uint.Z s.1 ≤ uint.Z γA.m0.1⌝))) := by
  iintro (%he | ⟨%he, %ps, Hsl, %l, #Hsn, Hrec, %s, %hs, Hc⟩)
  · ileft; ipureintro; exact he
  iright
  iexists ps, l
  iframe Hsl
  isplitl [Hrec]
  · iunfold walSnapsAt
    iapply (BigSepL2.bigSepL2_mono (fun _ _ => hrec _ _ _)) $$ Hrec
  iright
  iexists s
  have hne : l ≠ [] := by
    intro h; subst h; simp [walNewestPair] at hs
  isplitr
  · ipureintro; exact ⟨hne, hs⟩
  isplitr
  · icases Hsn with (#Hs | #Ht)
    · imodintro; ileft
      iapply (W.newestR_of_snaps γw l s (Or.inl ⟨hne, hs.symm⟩))
      iexact Hs
    · imodintro; iright; iexact Ht
  icases Hc with (#Hsd | ⟨-, %hle⟩)
  · ileft; iapply (hTk s.1); iexact Hsd
  · iright; ipureintro
    have h1 : uint.nat s.1 ≤ uint.nat γA.m0.1 := Nat.le_trans hle hm
    word

/-- (I-W, I-S) **The W06 VSE adapter at `PostEmpty := False`** (C3.5, codex-1 #92 7679359049): as `vse_of_walR`, over
the non-empty scans `specNE`/`specAtNE`. -/
theorem vse_of_walRNE (R : ImgR GF) (W : RestartWI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (XE : Bool → IProp GF) (Tk : w64 → IProp GF) (γw γd γf : GName)
    (hP : walR.ValidSnapshotEntries.specNE R W cfg)
    (hA : walR.ValidSnapshotEntries.specAtNE R W cfg (fun m => iprop(⌜m = W64 0⌝ ∗ XE false)))
    (hrec : ∀ (p : Loc) (j t : w64), W.recR γw p j t ⊢ walSnapIdTerm p (j, t))
    (hTk : ∀ j : w64, R.SD hG.goose_localGS γd γf (uint.nat j) ⊢ Tk j) :
    Perennial.EtcdGrove.wal.ValidSnapshotEntries.specVse (GF := GF) (hG := hG) cfg
      (fun b => iprop((W.sdAt γw γd γf ∗ R.CodeW hG.goose_localGS γw γf) ∗ XE b))
      (R.CodeW hG.goose_localGS γw γf) iprop(False)
      (fun s => iprop(□ (W.newestR γw s ∨ W.tornR γw))) Tk := by
  intro beExist γA γB P bl be hbe
  cases beExist with
  | false =>
    have hA0 := hA γw γd γf (W64 0)
    simp only at hA0
    iintro %Φ ⟨#Hpkg, #Hz, ⟨⟨Hsd, Hc⟩, HX⟩, -⟩ HΦ
    wp_apply hA0 $$ [Hsd Hc HX] as %sl %err ⟨Hc, Hr⟩
    · iframe Hsd Hc HX
      try iframe #
      try (ipureintro; rfl)
    iapply HΦ
    iframe Hc
    iapply (vse_postNE_of_walR R W γw γd γf Tk hrec hTk 0 γA (Nat.zero_le _) sl err)
    iexact Hr
  | true =>
    simp only [↓reduceIte]
    iintro %Φ ⟨#Hpkg, #Hz, ⟨⟨Hsd, Hc⟩, -⟩, #HM⟩ HΦ
    wp_apply (hP γw γd γf γA.m0.1) $$ [Hsd Hc] as %sl %err ⟨Hc, Hr⟩
    · iframe Hsd Hc
      try iframe #
      try (imodintro; iexists γA, γB, P, bl, be; iframe HM)
      try (ipureintro; rfl)
    iapply HΦ
    iframe Hc
    iapply (vse_postNE_of_walR R W γw γd γf Tk hrec hTk (uint.nat γA.m0.1) γA (Nat.le_refl _) sl err)
    iexact Hr

/-- (I-W, I-S) The non-empty absent arm is vacuous at `XE false = False`. -/
theorem vse_absentNE_none (R : ImgR GF) (W : RestartWI GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    walR.ValidSnapshotEntries.specAtNE R W cfg (fun m => iprop(⌜m = W64 0⌝ ∗ ⌜(false : Bool) = true⌝)) := by
  intro γw γd γf m
  iintro %Φ ⟨-, -, -, -, -, %hf⟩ -
  exact absurd hf (by decide)

end adapter

end Perennial.EtcdGrove.etcd_dist.Skel

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage SDK)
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

/-- (I-S) **The scan's certificate for a recovery** at the member (codex-1 7677578942): the newest pair's index has
the snapshot hook's certificate at the walk's floor `γf` (`SDK srvSnapSd`), or its `.snap.db` saved. -/
def w06Tk (L : GooseLocalGS etcdDistGF) (γf : GName) (j : w64) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) (uint.nat j) ∨
    snapSaved (memberDataNU c d bl i).γsd j)

/-- (I-W, I-S) **W06's VSE scan at the member's restart image** (C1.1/C1.2): `specVse` at the scan's pre
`(W.sdAt ∗ R.CodeW) ∗ ⌜b = true⌝` (`XE b := ⌜b = true⌝`, the restart store's `Exist` evidence, agy-1's),
`WPost := R.CodeW`, `PostEmpty`/`PostPair` the WAL's `snapsR`/`newestR` or `tornR`, `Tk := w06Tk`, from
`restart_wal_vse` (premise `restartTornScan.law`, unchanged). -/
theorem w06_vse (a : Inputs) (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : (member c d bl i a).cfgOk cfg) (hT : restartTornScan.law c d bl i L) (γw γd γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Perennial.EtcdGrove.wal.ValidSnapshotEntries.specVse (GF := etcdDistGF) cfg
      (fun b => iprop(((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i a).CodeW (atCtx L) γw γf) ∗
        ⌜b = true⌝))
      ((member c d bl i a).CodeW (atCtx L) γw γf)
      iprop(□ ((seamWI c d bl i L cfg).snapsR γw [] ∨ (seamWI c d bl i L cfg).tornR γw))
      (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
      (w06Tk c d bl i L γf) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact vse_of_walR (member c d bl i a) (seamWI c d bl i L cfg) cfg (fun b => iprop(⌜b = true⌝))
    (w06Tk c d bl i L γf) γw γd γf (restart_wal_vse c d bl i a L cfg hc hT)
    (vse_absent_none (member c d bl i a) (seamWI c d bl i L cfg) cfg)
    (fun _ _ _ => .rfl)
    (fun j => by unfold w06Tk; iintro H; ileft; iExactEq H; rfl)

/-- (I-W, I-S) **W06's VSE scan at `PostEmpty := False`** (C3.5; option (a), codex-1 #92 7679359049): `w06_vse` over
the member's non-empty scan `hNE` (`walR.ValidSnapshotEntries.specNE` at `seamWI`: the wal-vse owner's, through
`scanResultR`), the zero pair kept as the newest. -/
theorem w06_vseNE (a : Inputs) (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hNE : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      walR.ValidSnapshotEntries.specNE (member c d bl i a) (seamWI c d bl i L cfg) cfg) (γw γd γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    Perennial.EtcdGrove.wal.ValidSnapshotEntries.specVse (GF := etcdDistGF) cfg
      (fun b => iprop(((seamWI c d bl i L cfg).sdAt γw γd γf ∗ (member c d bl i a).CodeW (atCtx L) γw γf) ∗
        ⌜b = true⌝))
      ((member c d bl i a).CodeW (atCtx L) γw γf) iprop(False)
      (fun s => iprop(□ ((seamWI c d bl i L cfg).newestR γw s ∨ (seamWI c d bl i L cfg).tornR γw)))
      (w06Tk c d bl i L γf) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  exact vse_of_walRNE (member c d bl i a) (seamWI c d bl i L cfg) cfg (fun b => iprop(⌜b = true⌝))
    (w06Tk c d bl i L γf) γw γd γf hNE
    (vse_absentNE_none (member c d bl i a) (seamWI c d bl i L cfg) cfg)
    (fun _ _ _ => .rfl)
    (fun j => by unfold w06Tk; iintro H; ileft; iExactEq H; rfl)

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
