/- Lean-first (no Rocq counterpart).

# The first start's `db` row at the crash-mode open's commit and at the `e` flip: the `γk` one-shot (hNS H7, N4 T4
rev. 3, G-F2; coordinator-E #84 7547214090; 2026-12-09)

The `db` row's `dbKeepF` arm holds half of the backend file's one-shot `γk`, pending, and code holds the other half
(`bootstrapContractK`'s pre). At the open's commit, code takes the arm (refuting `dbOpenF` by `γc`'s pending token,
which code holds until then), joins `γk`'s halves and shoots it at the open's inode (`dataDbRow_takeK`). At the `e`
flip, code's copy of the shot refutes the `dbKeepF` arm, so the row is `dbOpenF` (`dataDbRow_openArm`).
(`notes/specs-only/ledger.md`, "T4 rev. 3 (G-F2)".)

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepBlankOn
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.FileDur
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepCreateEnd
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSnapCarve

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs

section restrict
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
/-! ### Restricting a claim's history at the flip: the crash shape and a name's crash outcome carry over -/

/-- A history's entry after a crash depends on the kept entries writing that name only. -/
theorem valAfter_congrK (h : NamesH) (j : Ino) (b : GoString) (K K' : Nat → Prop)
    (hK : ∀ xe ∈ h.ents, xe.2.1.op.Writes j b → (K xe.1 ↔ K' xe.1)) :
    h.valAfter j K b = h.valAfter j K' b := by
  classical
  unfold NamesH.valAfter
  rw [List.filter_congr (q := fun xe => decide (K' xe.1 ∧ xe.2.1.op.Writes j b)) (fun xe hxe => by
    by_cases hw : xe.2.1.op.Writes j b
    · have := hK xe hxe hw
      simp only [hw, and_true, decide_eq_decide]
      exact this
    · simp [hw])]

/-- An entry writing a kept name is in the restriction, at its index. -/
theorem restrict_ents_of (h : NamesH) (j : Ino) (M : NameSet) (xe : Nat × Fs.LogEntry × Ents) (hxe : xe ∈ h.ents)
    (hw : ∃ b, M.Mem b ∧ xe.2.1.op.Writes j b) :
    (xe.1, xe.2.1, restrictN M xe.2.2) ∈ (h.restrict j M).ents := by
  classical
  unfold NamesH.restrict
  simp only [List.mem_map, List.mem_filter]
  exact ⟨xe, ⟨hxe, decide_eq_true hw⟩, rfl⟩

/-- The restriction's entries are the history's, at their indices. -/
theorem restrict_ents_mem (h : NamesH) (j : Ino) (M : NameSet) (xe : Nat × Fs.LogEntry × Ents)
    (hxe : xe ∈ (h.restrict j M).ents) :
    ∃ xe0 ∈ h.ents, xe.1 = xe0.1 ∧ xe.2.1 = xe0.2.1 ∧ xe.2.2 = restrictN M xe0.2.2 := by
  classical
  unfold NamesH.restrict at hxe
  simp only [List.mem_map, List.mem_filter] at hxe
  obtain ⟨xe0, ⟨hm, -⟩, rfl⟩ := hxe
  exact ⟨xe0, hm, rfl, rfl, rfl⟩

/-- A restricted history reads its names as the history does. -/
theorem valAfter_restrictIn (h : NamesH) (j : Ino) (M : NameSet) (K : Nat → Prop) (b : GoString)
    (hb : M.Mem b) : (h.restrict j M).valAfter j K b = h.valAfter j K b := by
  classical
  unfold NamesH.valAfter NamesH.restrict
  simp only [List.filter_map, Function.comp_def, List.filter_filter]
  rw [List.filter_congr (q := fun xe => decide (K xe.1 ∧ xe.2.1.op.Writes j b))
    (fun xe _ => by
      by_cases hw : xe.2.1.op.Writes j b
      · simp only [hw, and_true]
        have hex : ∃ b, M.Mem b ∧ xe.2.1.op.Writes j b := ⟨b, hb, hw⟩
        simp only [decide_eq_true hex, Bool.and_true]
      · simp [hw])]
  rw [List.getLast?_map]
  cases (h.ents.filter (fun xe => decide (K xe.1 ∧ xe.2.1.op.Writes j b))).getLast? with
  | none => simp [restrictN_lookup _ _ _ hb]
  | some xe => simp [restrictN_lookup _ _ _ hb]

/-- A restricted history has none of the other names. -/
theorem valAfter_restrictOut (h : NamesH) (j : Ino) (M : NameSet) (K : Nat → Prop) (b : GoString)
    (hb : ¬ M.Mem b) : (h.restrict j M).valAfter j K b = none := by
  classical
  unfold NamesH.valAfter
  split
  · rename_i xe hl
    have hm := List.mem_of_getLast? hl
    rw [List.mem_filter] at hm
    obtain ⟨xe0, -, -, -, he⟩ := restrict_ents_mem h j M xe hm.1
    rw [he]; exact restrictN_lookup_not _ _ _ hb
  · simp only [NamesH.restrict]; exact restrictN_lookup_not _ _ _ hb

/-- (T4 rev. 3, the flip) **A name's crash outcome carries to its restricted claim**. -/
theorem crashLeaves_restrictIn {h : NamesH} {j : Ino} {b : GoString} {P : Option Node → Prop} {n : Nat}
    (M : NameSet) (hb : M.Mem b) (hc : backend.CrashLeaves h j b P n) : backend.CrashLeaves (h.restrict j M) j b P n := by
  classical
  intro K hK
  rw [valAfter_restrictIn h j M K b hb]
  have e : h.valAfter j K b =
      h.valAfter j (fun y => K y ∨ (y < n ∧ ∀ xe ∈ (h.restrict j M).ents, xe.1 ≠ y)) b := by
    apply valAfter_congrK
    intro xe hxe hw
    have hr := restrict_ents_of h j M xe hxe ⟨b, hb, hw⟩
    constructor
    · exact fun hk => .inl hk
    · rintro (hk | ⟨-, hne⟩)
      · exact hk
      · exact absurd rfl (hne (xe.1, xe.2.1, restrictN M xe.2.2) hr)
  rw [e]
  apply hc
  intro xe hxe hlt
  by_cases hex : ∃ xe' ∈ (h.restrict j M).ents, xe'.1 = xe.1
  · obtain ⟨xe', hm, heq⟩ := hex
    left; rw [← heq]; exact hK xe' hm (heq ▸ hlt)
  · right; exact ⟨hlt, fun xe' hm heq => hex ⟨xe', hm, heq⟩⟩

/-- (T4 rev. 3, the flip) **The data row's crash shape with the snapshot directory's claim restricted off `db`**: a
crash keeping the restricted claims' entries reads every name as one keeping more of `hs`'s (its `db` entries), and
`db` itself as absent. -/
theorem dataLeftH_restrictDb (jd : Ino) (cd : DirCl) (jm : Ino) (cm : DirCl) (js : Ino) (hs : NamesH) (n : Nat)
    (blank : Bool) (hH : dataLeftH jd cd (some (jm, cm, some (js, hs))) n blank) :
    dataLeftH jd cd (some (jm, cm, some (js, hs.restrict js (.except [go!"db"])))) n blank := by
  classical
  intro K hK
  generalize hhs' : hs.restrict js (.except [go!"db"]) = hs' at hK ⊢
  let K' : Nat → Prop := fun y => K y ∨ (y < n ∧ ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs'))), ∀ xe ∈ c.ents, xe.1 ≠ y)
  have hKK : ∀ c ∈ dataHs cd (some (jm, cm, some (js, hs'))), ∀ xe ∈ c.ents, (K' xe.1 ↔ K xe.1) := by
    intro c hc xe hxe
    constructor
    · rintro (hk | ⟨hlt, hne⟩)
      · exact hk
      · exact absurd rfl (hne c hc xe hxe)
    · exact fun hk => .inl hk
  have hP := hH K' (by
    intro c hc y e E hin hy
    by_cases hex : ∃ c' ∈ dataHs cd (some (jm, cm, some (js, hs'))), ∃ xe ∈ c'.ents, xe.1 = y
    · obtain ⟨c', hc', xe, hxe, rfl⟩ := hex
      exact .inl (hK c' hc' xe.1 xe.2.1 xe.2.2 hxe hy)
    · exact .inr ⟨hy, fun c' hc' xe hxe heq => hex ⟨c', hc', xe, hxe, heq⟩⟩)
  have hcd : ∀ c ∈ cd.hs, c ∈ dataHs cd (some (jm, cm, some (js, hs'))) := fun c hc => by simp [dataHs, hc]
  have hcm : ∀ c ∈ cm.hs, c ∈ dataHs cd (some (jm, cm, some (js, hs'))) := fun c hc => by simp [dataHs, hc]
  have hhs : hs' ∈ dataHs cd (some (jm, cm, some (js, hs'))) := by simp [dataHs]
  have dirval : ∀ (j : Ino) (c : DirCl), (∀ h ∈ c.hs, h ∈ dataHs cd (some (jm, cm, some (js, hs')))) → c.val j K' = c.val j K := by
    intro j c hc
    funext b
    cases c with
    | whole h =>
      exact valAfter_congrK h j b K' K (fun xe hxe _ => hKK h (hc h (by simp [DirCl.hs])) xe hxe)
    | split x h1 h2 =>
      simp only [DirCl.val]
      split
      · exact valAfter_congrK h1 j b K' K (fun xe hxe _ => hKK h1 (hc h1 (by simp [DirCl.hs])) xe hxe)
      · exact valAfter_congrK h2 j b K' K (fun xe hxe _ => hKK h2 (hc h2 (by simp [DirCl.hs])) xe hxe)
  have e1 := dirval jd cd hcd
  have e2 := dirval jm cm hcm
  have e3 : ∀ b, b ≠ go!"db" → hs.valAfter js K' b = hs'.valAfter js K b := by
    intro b hb
    have hmb : (NameSet.except [go!"db"]).Mem b := by simp [NameSet.Mem, hb]
    rw [← hhs', valAfter_restrictIn hs js _ K b hmb]
    apply valAfter_congrK
    intro xe hxe hw
    have hr := restrict_ents_of hs js _ xe hxe ⟨b, hmb, hw⟩
    rw [hhs'] at hr
    exact hKK hs' hhs (xe.1, xe.2.1, restrictN (.except [go!"db"]) xe.2.2) hr
  have e4 : hs'.valAfter js K go!"db" = none := by
    rw [← hhs']; exact valAfter_restrictOut hs js _ K _ (by simp [NameSet.Mem])
  unfold dataLeftP at hP ⊢
  rw [e1] at hP
  obtain ⟨h1, h2, h3⟩ := hP
  refine ⟨h1, h2, ?_⟩
  rcases h3 with h3 | ⟨jm', cm', ss, hms, hmem, h4, h5, h6⟩
  · exact .inl h3
  · simp only [Option.some.injEq, Prod.mk.injEq] at hms
    obtain ⟨rfl, rfl, rfl⟩ := hms
    rw [e2] at h4 h5 h6
    refine .inr ⟨_, _, some (js, hs'), rfl, hmem, h4, h5, ?_⟩
    rcases h6 with h6 | ⟨js', hs0, hss, hsnap, h7, h8, h9, h10⟩
    · exact .inl h6
    · simp only [Option.some.injEq, Prod.mk.injEq] at hss
      obtain ⟨rfl, rfl⟩ := hss
      refine .inr ⟨_, hs', rfl, hsnap, ?_, ?_, .inl e4, ?_⟩
      · intro b hb
        by_cases hbd : b = go!"db"
        · subst hbd; simp
        · rw [← e3 b hbd] at hb; exact h7 b hb
      · unfold touchP at h8 ⊢
        rw [← e3 _ (by decide)]; exact h8
      · intro b J' hm
        by_cases hbd : b = go!"db"
        · subst hbd; rw [e4]; simp
        · rw [← e3 b hbd]; exact h10 b J' hm

end restrict

section shot
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (T4 rev. 3) **`γk`'s halves joined and shot** at the open's inode `i0`. -/
theorem dbK_shoot (γk : GName) (i0 : Ino) :
    ⊢ dghostVar (GF := GF) γk (DFrac.own (1 : Qp).half) (none : Option Ino) -∗
      dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Ino) ==∗ dghostVar γk DFrac.discard (some i0) := by
  iintro H1 H2
  imod dghostVar_update_halves (some i0) γk none none $$ H1 H2 with ⟨H1, -⟩
  iapply dghostVar_persist γk _ (some i0) $$ H1

/-- (T4 rev. 3) `γk` pending (any fraction) is not shot. -/
theorem dbK_pending_shot (γk : GName) (q : Qp) (i0 : Ino) :
    dghostVar (GF := GF) γk (DFrac.own q) (none : Option Ino) ∗ dghostVar γk DFrac.discard (some i0) ⊢ False := by
  iintro ⟨H1, H2⟩
  ihave %Hv := dghostVar_agree γk (none : Option Ino) (DFrac.own q) (some i0) DFrac.discard $$ H1 H2
  exfalso; exact absurd Hv (by simp)

/-- (T4 rev. 3, step 10) **The `db` row at the open's commit**: with `γc` pending (code's, `own 1`: `dbOpenF` holds it,
so the row is at its `dbKeepF` arm) and code's half of `γk`, the arm's file and durability condition for the open, and
`γk` shot at the open's inode `i0` (a copy for code; the row closes at `dbOpenF`, which holds no `γk`). -/
theorem dataDbRow_takeK (jm : Ino) (hm : DirCl) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data)
    (γc γo γoq γk : GName) (i0 : Ino) :
    ⊢ dataDbRow false (some (jm, hm, some (js, hs))) n blank D γc γo γoq γk -∗
      dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) -∗
      dghostVar γk (DFrac.own (1 : Qp).half) (none : Option Ino) ==∗
      ⌜dbDurOk js hs n⌝ ∗ dbKeepF (G := hG.goose_globalGS) (L := hG.goose_localGS) js hs n blank D ∗
        dghostVar γc (DFrac.own 1) (none : Option SrvOpenKeyT) ∗ dghostVar γk DFrac.discard (some i0) := by
  iintro Hrow Hc Hk
  simp only [dataDbRow]
  icases Hrow with (⟨%hok, Hdb, Hk'⟩ | ⟨-, Hop⟩)
  · imod dbK_shoot γk i0 $$ Hk' Hk with #Hs
    imodintro
    iframe Hdb Hc Hs
    ipureintro; exact hok
  · iexfalso
    iunfold dbOpenF at Hop
    icases Hop with ⟨%i, %D, %KB, -, -, -, -, Hc', -⟩
    ihave %Hv := dghostVar_valid_2 γc (none : Option SrvOpenKeyT) (DFrac.own 1) none (DFrac.own 1) $$ Hc Hc'
    exfalso
    have h := DFrac.valid_own_op Hv.1
    exact absurd h (by decide)

/-- (T4 rev. 3, the `e` flip) **The `db` row after the open's commit is `dbOpenF`**: code's copy of `γk`'s shot
refutes the `dbKeepF` arm. -/
theorem dataDbRow_openArm (jm : Ino) (hm : DirCl) (js : Ino) (hs : NamesH) (n : Nat) (blank : Bool) (D : bbolt.Data)
    (γc γo γoq γk : GName) (i0 : Ino) :
    ⊢ dghostVar γk DFrac.discard (some i0) -∗
      dataDbRow false (some (jm, hm, some (js, hs))) n blank D γc γo γoq γk -∗
      ⌜blank = false⌝ ∗ dbOpenF js hs n γc γo γoq := by
  iintro #Hs Hrow
  simp only [dataDbRow]
  icases Hrow with (⟨-, -, Hk⟩ | Hop)
  · iexfalso
    iapply dbK_pending_shot γk _ i0
    iframe Hk Hs
  · iexact Hop

/-- (T4 rev. 3, the `e` flip) **A path that is a root names the root's directory**: `osPathS R dd dq j` with
`(dd, jd0) ∈ R` gives `j = jd0`, and the roots are well-formed (`RootsOk R`; no root is under another,: no root is under another, so the path's root is `dd`
itself and it has no components). Code's data-directory path (`dataAreaLeftK`'s, at the WAL area's roots by
`Fs.wp_osSharedAgree`) against the slot row's root. -/
theorem osPathS_rootIno (R : Roots) (dd : GoString) (dq : DFrac) (j jd0 : Ino) (hjd : (dd, jd0) ∈ R) :
    ⊢ osPathS (GF := GF) R dd dq j -∗ ⌜j = jd0 ∧ RootsOk R⌝ ∗ osPathS (GF := GF) R dd dq j := by
  unfold osPathS
  iintro ⟨%r, %j0, %cs, %hp, Hs⟩
  obtain ⟨hR, hr, hcs, hpe⟩ := hp
  have hrd : r = dd := Classical.byContradiction fun hne =>
    (hR.2.2 (r, j0) hr).2 (dd, jd0) hjd hne (by rw [hpe]; exact isUnder_joinPath r cs)
  subst hrd
  have hcs0 : cs = [] := joinPath_inj hcs (by simp) (hpe.symm.trans (by simp [joinPath]))
  subst hcs0
  have hj0 := roots_root_unique R hR r j0 jd0 hr hjd
  subst hj0
  simp only [osSpine]
  icases Hs with %hj
  isplitr
  · ipureintro; exact ⟨hj.symm, hR⟩
  iexists r, j0, []
  isplitr
  · ipureintro; exact ⟨hR, hr, hcs, hpe⟩
  simp only [osSpine]
  ipureintro; exact hj

/-- (T4 rev. 3, the `e` flip, the data row) **The data row at the backend's move**: the row before it
(`dataKeepF h dd blank false`), with the slot's durable spine `member/snap` from the data directory's root `jd0`
(`dd`'s) to `J`, code's copy of `γk`'s shot at `i0` and code's half of the snapshot directory's claim `hs`: `blank`
is `false` and the `db` row is `dbOpenF` (`dataDbRow_openArm`), which comes out; the claim on `J`, joined, is split at
`db`: the row keeps half of `.except [db]` (`dataSubRow true`, its crash shape by `dataLeftH_restrictDb`), code gets the
other half and the whole `.only [db]`. (hNS H7, T4 rev. 4) The row's state ghost `γdr` follows the restricted claim,
code's half (at `x0`) with it. -/
theorem dataKeepF_flipE (h : WalH GF) (dd : GoString) (blank : Bool) (γc γo γoq γk γdr : GName) (R : Roots) (jd0 J : Ino)
    (hs : NamesH) (i0 : Ino) (x0 : Ino × DirCl × DataSub × bbolt.Data) {E : CoPset} (hE : ↑osShN ⊆ E)
    (hR : RootsOk h.R) (hjd : (dd, jd0) ∈ h.R) :
    ⊢ (letI := h.ext; letI := h.semOk; letI := h.has; iprop(
      osSharedInv R -∗ osSpineDur jd0 [go!"member", go!"snap"] J -∗ dghostVar γk DFrac.discard (some i0) -∗
      osNames J (.except []) (DFrac.own (1 : Qp).half) hs -∗ dataKeepF h dd blank false γc γo γoq γk γdr -∗
      ghostVar γdr (1 : Qp).half x0 ={E}=∗
        ⌜blank = false⌝ ∗ (∃ n, dbOpenF J hs n γc γo γoq) ∗ dataKeepF h dd false true γc γo γoq γk γdr ∗
        (∃ x : Ino × DirCl × DataSub × bbolt.Data, ghostVar γdr (1 : Qp).half x) ∗
        osNames J (.except [go!"db"]) (DFrac.own (1 : Qp).half) (hs.restrict J (.except [go!"db"])) ∗
        osNames J (.only [go!"db"]) (DFrac.own 1) (hs.restrict J (.only [go!"db"])))) := by
  try simp only []
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold dataKeepF
  simp only [osSpineDur]
  iintro #Hsi #Hsp #Hk Hsc Hrow Hx0
  icases Hrow with ⟨%jd, %cd, %ms, %n, %Dd, ⟨%hjd', %hne, %hcl, %hlen, %hH⟩, Hcd, Hms, #Hn, Hdr, Hdb⟩
  have hj := roots_root_unique h.R hR dd jd jd0 hjd' hjd
  subst hj
  icases Hsp with ⟨%hm, %J1, #Hm, %-, #Hcm, %hs1, %J2, #Hs1, %-, #Hcs, %hJ⟩
  subst J2
  imod DirCl.spine_agree R jd _ cd go!"member" hm hE $$ Hsi Hm Hcd with ⟨⟨%hmIn, %hvm⟩, Hcd⟩
  unfold backend.nameCrash
  icases Hcm with ⟨%n1, #Hn1, %hc1⟩
  icases Hcs with ⟨%n2, #Hn2, %hc2⟩
  have hJ1 : cd.val jd (fun _ => True) go!"member" = some (.dir J1) := by
    rw [hvm]; exact hc1 _ (fun _ _ _ => trivial)
  obtain ⟨-, -, hP⟩ := hH (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
  rcases hP with ⟨hn0, -⟩ | ⟨jm, cm, ss, hms, hjm, -, -, hss⟩
  · rw [hJ1] at hn0; cases hn0
  rw [hJ1] at hjm
  cases hjm
  subst hms
  rcases ss with _ | ⟨js, hsr⟩
  · -- no `snap` in the row: the spine's durable `snap` refutes it
    simp only [dataSubRow, dataSubClaims]
    imod DirCl.spine_agree R J1 _ cm go!"snap" hs1 hE $$ Hsi Hs1 Hms with ⟨⟨%-, %hvs⟩, -⟩
    exfalso
    have hJ2 : cm.val J1 (fun _ => True) go!"snap" = some (.dir J) := by
      rw [hvs]; exact hc2 _ (fun _ _ _ => trivial)
    rcases hss with ⟨hn0, -⟩ | ⟨_, _, hss, -⟩
    · rw [hJ2] at hn0; cases hn0
    · cases hss
  simp only [dataSubRow, dataSubClaims]
  icases Hms with ⟨Hcmo, Hsr⟩
  imod DirCl.spine_agree R J1 _ cm go!"snap" hs1 hE $$ Hsi Hs1 Hcmo with ⟨⟨%-, %hvs⟩, Hcmo⟩
  have hJ2 : cm.val J1 (fun _ => True) go!"snap" = some (.dir J) := by
    rw [hvs]; exact hc2 _ (fun _ _ _ => trivial)
  rcases hss with ⟨hn0, -⟩ | ⟨js', hs', hss, hjs, -⟩
  · rw [hJ2] at hn0; cases hn0
  simp only [Option.some.injEq, Prod.mk.injEq] at hss
  obtain ⟨rfl, rfl⟩ := hss
  rw [hJ2] at hjs
  cases hjs
  ihave %Heq := osNames_agree _ _ _ _ _ _ $$ Hsr Hsc
  subst Heq
  ihave ⟨%hb, Hop⟩ := dataDbRow_openArm J1 cm J hsr n blank Dd γc γo γoq γk i0 $$ Hk Hdb
  subst hb
  ihave Hw := (osNames_join J (.except []) (1 : Qp).half (1 : Qp).half hsr (Qp.half_add_half 1)).1 $$ [Hsr Hsc]
  · iframe Hsr Hsc
  imod osNames_splitAt R J go!"db" hsr hE $$ Hsi Hw with ⟨Hon, Hex⟩
  ihave ⟨Hex1, Hex2⟩ := (osNames_join J (.except [go!"db"]) (1 : Qp).half (1 : Qp).half _ (Qp.half_add_half 1)).2 $$ Hex
  imod ghostVar_update_halves
    ((jd, cd, (some (J1, cm, some (J, hsr.restrict J (.except [go!"db"]))) : DataSub), Dd)) γdr _ _
    $$ Hx0 Hdr with ⟨Hx0, Hdr⟩
  imodintro
  isplitr
  · ipureintro; rfl
  isplitl [Hop]
  · iexists n; iexact Hop
  iframe Hex2 Hon
  isplitr [Hx0]
  rotate_left
  · iexists _; iexact Hx0
  iexists jd, cd, some (J1, cm, some (J, hsr.restrict J (.except [go!"db"]))), n, Dd
  isplitr
  · ipureintro; exact ⟨hjd', hne, hcl, hlen, dataLeftH_restrictDb jd cd J1 cm J hsr n false hH⟩
  iframe Hcd Hn Hdr
  simp only [dataDbRow]
  iframe Hcmo Hex1

/-- The data row's root facts: its data directory is a root of the row's roots, other than the WAL area's root, and
clean. -/
theorem dataKeepF_root (h : WalH GF) (dd : GoString) (blank e : Bool) (γc γo γoq γk γdr : GName) :
    dataKeepF h dd blank e γc γo γoq γk γdr ⊢
      ⌜∃ jd, (dd, jd) ∈ h.R ∧ dd ≠ h.r ∧ cleanAbsPath dd⌝ ∗ dataKeepF h dd blank e γc γo γoq γk γdr := by
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold dataKeepF
  iintro ⟨%jd, %cd, %ms, %n, %Dd, %hp, Hcd, Hms, Hn, Hdr, Hdb⟩
  isplitr
  · ipureintro; exact ⟨jd, hp.1, hp.2.1, hp.2.2.1⟩
  iexists jd, cd, ms, n, Dd
  iframe Hcd Hms Hn Hdb Hdr
  ipureintro; exact hp

theorem osShN_sub_srvKeep : (↑osShN : CoPset) ⊆ ⊤ \ ↑srvKeepN := by
  have h : (↑srvKeepN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
  intro p hp
  exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h p ⟨hn, hp⟩⟩

/-- The snapshot directory of a clean absolute data directory is the spine `member/snap` below it. -/
theorem snapDirOf_joinPath {dd : GoString} (hcl : cleanAbsPath dd) :
    config.snapDirOf dd = joinPath dd [go!"member", go!"snap"] := by
  rw [config.snapDirOf_cleanAbs (bootSnap.cleanAbs_of_cleanAbsPath hcl)]
  simp [Fs.child, joinPath, List.append_assoc]

instance srvOpenKbLaw_persistent (Kb : SrvKN GF → IProp GF) (kp : SrvKN GF)
    (KB IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γt gq : GName) :
    Persistent (srvOpenKbLaw Kb kp KB IC Out gic gout γt gq) := by
  unfold srvOpenKbLaw; infer_instance

/-- (hNS H7, N4 T4 rev. 3, 2026-12-09; composition-draft §2, §6; the `e` flip) **The backend's move**,
`.first false false false ↦ .first false false true`, after `bootstrapBackend`'s open committed (its commit moved the
row's `db` row to `dbOpenF` and shot `γk` at the open's inode `i0`, `dataDbRow_takeK`): code's copy of the shot refutes
the `dbKeepF` arm (`dataDbRow_openArm`), so `blank = false` and the row's `dbOpenF` gives `γc`'s pending token, the
token of the open's crashed side (`token γo`, `γt` by `hγt`) and two credits; the record `bkRecAt` and the law
`srvOpenLeftLaw` are dropped (G-F1: code's `cmtInvKc` at the contract's `KB` is used). The snapshot directory's claim
(the row's half and code's, joined) is split at `db` (`dataKeepF_flipE`): the slot keeps half of `.except [db]`, (O1)
`srvOpenKbLaw` takes half of `.only [db]` with code's `nameCrash` (restricted, `crashLeaves_restrictIn`) as
`srvDbName k`, the commit invariant, the token and a credit, to `Kb k`; `γc`'s token goes to the tie
(`srvKeepFirst_eArm`), and the data row is raised to `blank = true` (`dataKeepF_blankOn`). The row is closed at the
witness's WAL handle `h' := {h with md := walMetaEnc id kp.cid}` (§6 (c1): at `blank = false` nothing in the row reads
`md`), the witness `k := {kp with h := h', i0, γb := γB.db, J := js, jd}`.

Code's inputs beyond §2: its data directory's path `osPathS kp.h.R dd dq jd`, given back untouched, which says that
`jd` is the row's root (`osPathS_rootIno`); `wp_proofFirstK` holds it from `dataAreaLeftK` (`BootLeftS.lean:262-269`,
in `wal.bootResLeftKA`, `KeepSlotRows.lean:73-77`; steps 1-3 borrow it and step 15 puts it in `dataHalfK`), at the
WAL area's roots by `Fs.wp_osSharedAgree` (`GooseLang/Ext/Fs/TreeSharedRoots.lean:60`) against `walAreaOk`'s
`osSharedInv a.R`; and `hfits : Fs.DirFits dd`, from `bootCfgFresh` (`InvBoot.lean:704-706`) in the contract's pre, at
`wp_proofFirstK` (for `srvKNOk`'s snapshot paths, `snap.pathFits_snapDBPath`). -/
theorem srvKeepFirst_flipE (γ : SrvRaft) (id : w64) (dd : GoString) (γd : GName) (Kb Kbc : SrvKN GF → IProp GF)
    (kr : SrvKeepKey GF) (γph γt0 : GName) (kp : SrvKN GF) (KB IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF)
    (gic gout γt gq : GName) (γB : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (i0 : Ino) (js jd : Ino) (hs : NamesH)
    (dq : DFrac) (hkr : ∀ k : SrvKN GF, srvKPayEq k kp → ∀ ph, kr ph k) (hγt : γt = kp.γo) (hγq : gq = kp.γoq)
    (hfits : Fs.DirFits dd) (x0 : Ino × DirCl × DataSub × bbolt.Data) :
    ⊢ srvKeepInv (lctx := hG.goose_localGS.goose_go_local_context) γ id dd γd RaftState.init Kb Kbc kr γph γt0
        hG.goose_localGS -∗
      srvKeepPh γph (1 : Qp).half (.first false false false) -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      srvOpenKbLaw Kb kp KB IC Out gic gout γt gq -∗
      backend.cmtInvKc γB P W Pk KB IC Out gic gout γt -∗ backend.inoPark γB.db i0 gq -∗
      osPathS kp.h.R dd dq jd -∗
      osNames js (.except []) (DFrac.own (1 : Qp).half) hs -∗ osSpineDur jd [go!"member", go!"snap"] js -∗
      backend.nameCrash hs js go!"db" (backend.durNamed i0) -∗
      dghostVar kp.γk DFrac.discard (some i0) -∗
      -- (hNS H7, T4 rev. 4) code's half of the data row's state ghost, moved with the row's claim
      ghostVar kp.γdr (1 : Qp).half x0 ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ srvKeepPh γph (1 : Qp).half (.first false false true) ∗
      osPathS kp.h.R dd dq jd ∗ (∃ x : Ino × DirCl × DataSub × bbolt.Data, ghostVar kp.γdr (1 : Qp).half x) ∗
      ∃ k : SrvKN GF, ⌜srvKPayEq k kp ∧ k.i0 = i0 ∧ k.γb = γB.db ∧ k.J = js ∧ k.jd = jd ∧ srvKNOk γ id dd k ∧
          kr (.first false false true) k⌝ ∗
        osNames js (.except [go!"db"]) (DFrac.own (1 : Qp).half) (hs.restrict js (.except [go!"db"])) ∗
        osNames js (.only [go!"db"]) (DFrac.own (1 : Qp).half) (hs.restrict js (.only [go!"db"])) := by
  iintro #Hinv Hph Hnc #HO1 #Hcmt #Htag Hpath Hsc #Hsp #Hnm #Hk Hx0
  imod srvKeepInv_acc γ id dd γd RaftState.init Kb Kbc kr γph γt0 hG.goose_localGS ⊤ (fun _ _ => CoPset.mem_full)
    $$ Hinv Hnc with ⟨Hnc, Hb, Hcl⟩
  iunfold srvKeepBody at Hb
  icases Hb with ⟨>Hlc, Hb⟩
  unfold srvKeepPh
  imod later_exists_except0 $$ Hb with ⟨%ph, >Hph', Hat⟩
  icases ghostVar_agree _ _ _ _ _ $$ Hph Hph' with %Heq
  subst Heq
  simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte, Bool.or_false]
  icases Hat with ⟨-, Hat⟩
  imod later_exists_except0 $$ Hat with ⟨%h, Hat⟩
  imod later_exists_except0 $$ Hat with ⟨%blank, >%Hp, Hwk, Hrow, >%Hties, Hdk, Hrs, Hrest⟩
  have hkp : ∀ ph, kr ph kp := hkr kp (srvKPayEq_refl kp)
  have hha : kp.h.toWalA = h.toWalA := Hp.2.2.2.2.2 kp _ (hkp (.first false false false))
  -- the row's file-system instance is the program's (`HasExt`'s `sem_eq`)
  have hamb := (‹HasExt fsExt›).sem_eq
  obtain ⟨⟨ext, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩ := h
  have hS := hamb.symm.trans has.sem_eq
  clear hamb
  subst hS
  let hL : WalH GF := ⟨⟨_, semOk, has, Wg, Sio, sat, satL, cov, satM, R, jr, r, dir, fits, covP⟩, inj, w, γh, md, γhh⟩
  let h' : WalH GF := { hL with md := walMetaEnc id kp.cid }
  have hRk : kp.h.R = R := congrArg WalA.R hha
  -- the data row and the WAL area's keep, out of the later (a credit; `dbOpenF` gives two back)
  icases (lc_split (n := 1) (m := 1)).1 $$ Hlc with ⟨Hlc0, Hlc1⟩
  imod later_exists_except0 $$ Hdk with ⟨%γc1, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γo1, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γoq1, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γk1, Hdk⟩
  imod later_exists_except0 $$ Hdk with ⟨%γdr1, >%Hpin, Hdk⟩
  icombine Hwk Hdk as Hwd
  imod lc_fupd_elim_later (E := ⊤ \ ↑srvKeepN)
    (P := iprop(srvWalKeep hL ∗ dataKeepF hL dd blank false γc1 γo1 γoq1 γk1 γdr1)) $$ Hlc1 Hwd with ⟨Hwk, Hdk⟩
  iunfold srvWalKeep at Hwk
  icases Hwk with ⟨Hwi, Hct, #Hsh⟩
  obtain ⟨hpc, hpo, hpoq, hpk, hpdr⟩ := Hpin kp _ (hkp (.first false false false))
  -- code's data directory is the row's root
  ihave ⟨%hroot, Hdk⟩ := dataKeepF_root hL dd blank false γc1 γo1 γoq1 γk1 γdr1 $$ Hdk
  obtain ⟨jd', hjd', hne, hcl⟩ := hroot
  ihave ⟨%hjj, Hpath⟩ := osPathS_rootIno kp.h.R dd dq jd jd' (hRk ▸ hjd') $$ Hpath
  obtain ⟨hjj, hRok⟩ := hjj
  rw [hRk] at hRok
  subst hjj
  -- the data row at the move
  ihave Hk1 : dghostVar γk1 DFrac.discard (some i0) $$ [Hk]
  · rw [← hpk]; iexact Hk
  ihave Hx1 : ghostVar γdr1 (1 : Qp).half x0 $$ [Hx0]
  · rw [← hpdr]; iexact Hx0
  imod dataKeepF_flipE hL dd blank γc1 γo1 γoq1 γk1 γdr1 R jd js hs i0 x0 osShN_sub_srvKeep hRok hjd'
    $$ Hsh Hsp Hk1 Hsc Hdk Hx1 with ⟨%hb, Hop, Hdk, ⟨%x1, Hx1⟩, Hex, Hon⟩
  subst hb
  imod dataKeepF_blankOn hL dd γc1 γo1 γoq1 γk1 γdr1 R jd js osShN_sub_srvKeep hRok hjd' $$ Hsh Hsp Hdk with Hdk
  icases Hop with ⟨%n, Hop⟩
  unfold dbOpenF
  icases Hop with ⟨%i0', %D, %KB', ⟨%hfs, -⟩, Hrec, Hlc2, Hlc3, Hc, -⟩
  unfold backend.bkRecTok
  icases Hrec with ⟨%IC', %Out', %gic', %gout', %P', %W', %Pk', -, Htok, Htq⟩
  -- the witness
  let k : SrvKN GF := { kp with h := h', i0 := i0, γb := γB.db, J := js, jd := jd }
  have hpay : srvKPayEq k kp :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hha.symm, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hdir, hia, hclr, hsio, hrr, hkey⟩ := Hp
  have hγk := Hties.2 kp _ (hkp (.first false false false))
  have hu : IsUnder r dir := by
    right
    obtain ⟨-, hd⟩ := hia
    simp only at hd
    refine ⟨go!"wal", ?_⟩
    rw [hd]; simp [slashB, List.append_assoc]
  have hok : srvKNOk γ id dd k := by
    refine ⟨hγk.1, hdir, rfl, ?_, hfs, hjd', hrr, fun e => hne e.symm, hu, snapDirOf_joinPath hcl,
      fun i => snap.pathFits_snapDBPath hfits i⟩
    obtain ⟨r', hr'⟩ := hγk.1
    show kp.γ.snapLoc id = some kp.γd
    rw [hr']; exact hγk.2
  -- `Kb k` by (O1)
  ihave Htok' : token γt $$ [Htok]
  · rw [hγt, hpo]; iexact Htok
  -- (#92 landing 2b-2 stage 1) the opener's share, from the open's parked quarter and the row's token
  ihave Hhold : backend.inoHold γB.db k.i0 gq k.i0 $$ [Htq]
  · iapply backend.inoHold_init
    iframe Htag
    rw [hγq, hpoq]; iexact Htq
  ihave ⟨Hon1, Hon2⟩ := (osNames_join js (.only [go!"db"]) (1 : Qp).half (1 : Qp).half _ (Qp.half_add_half 1)).2 $$ Hon
  ihave Hdbn : bkImage.srvDbName k $$ [Hon1]
  · iunfold bkImage.srvDbName
    isplitr
    · ipureintro; exact hfs
    iframe Hsh
    iexists hs.restrict js (.only [go!"db"])
    iframe Hon1
    iunfold backend.nameCrash at Hnm
    icases Hnm with ⟨%nn, #Hlb, %hcr⟩
    iunfold backend.nameCrash
    iexists nn
    iframe Hlb
    ipureintro; exact crashLeaves_restrictIn _ (by simp [NameSet.Mem]) hcr
  have hpb : srvKPayEq k kp ∧ γB.db = k.γb := ⟨hpay, rfl⟩
  iunfold srvOpenKbLaw at HO1
  ihave HKb := HO1 $$ %k %γB %P %W %Pk %hpb Hcmt Hhold Htok' Hlc2 Hdbn
  -- the slot's `e` arm
  ihave Hc' : dghostVar kp.γc (DFrac.own 1) (none : Option SrvOpenKeyT) $$ [Hc]
  · rw [hpc]; iexact Hc
  imod srvKeepFirst_eArm γ id dd Kb kr kp hkr k hpay hok h' rfl $$ Hsp HKb Hk Hc' with ⟨-, Harm⟩
  -- the slot closed at `.first false false true`
  imod ghostVar_update_halves (SrvKeepPh.first false false true) γph _ _ $$ Hph Hph' with ⟨Hph, Hph'⟩
  ihave Hlc : £ 2 $$ [Hlc0 Hlc3]
  · iapply (lc_split (n := 1) (m := 1)).2; iframe Hlc0 Hlc3
  have hrowEq : ∀ γw, walNoSaveR h' false true γw = walNoSaveR hL false false γw := fun γw => by
    unfold walNoSaveR; simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]; rfl
  imod Hcl $$ [Hlc Hph' Hwi Hct Hrow Hdk Hrs Hrest Harm] with -
  · inext
    iunfold srvKeepBody
    unfold srvKeepPh
    iframe Hlc
    iexists SrvKeepPh.first false false true
    iframe Hph'
    simp only [srvKeepAt, Bool.false_eq_true, ↓reduceIte, Bool.or_true]
    isplitr
    · ipureintro; simp
    iexists h', false
    isplitr
    · ipureintro; exact ⟨hdir, hia, hclr, hsio, hrr, hkey⟩
    isplitl [Hwi Hct]
    · iunfold srvWalKeep
      iframe Hwi Hct Hsh
    isplitl [Hrow]
    · icases Hrow with ⟨%γw, %hγw, Hrow⟩
      iexists γw
      isplitr
      · ipureintro; exact hγw
      rw [hrowEq]; iexact Hrow
    isplitr
    · ipureintro; exact Hties
    isplitl [Hdk]
    · iexists γc1, γo1, γoq1, γk1, γdr1
      isplitr
      · ipureintro; exact Hpin
      rw [show dataKeepF h' dd true true γc1 γo1 γoq1 γk1 γdr1 = dataKeepF hL dd true true γc1 γo1 γoq1 γk1 γdr1 from rfl]
      iexact Hdk
    iframe Hrs
    icases Hrest with ⟨Htk, Hγd, -⟩
    iframe Htk Hγd
    icases Harm with ⟨%kk, %hkk, Hs2, Hb2, Hk2, Ht2⟩
    iexists kk
    iframe Hs2 Hb2 Hk2
    isplitr
    · ipureintro; exact hkk
    icases Ht2 with (⟨-, Ht2⟩ | ⟨%hf, -⟩)
    · ileft
      iframe Ht2
      ipureintro; rfl
    · cases hf
  imodintro
  iframe Hnc Hph Hpath
  isplitl [Hx1]
  · iexists x1; rw [hpdr]; iexact Hx1
  iexists k
  iframe Hex Hon2
  ipureintro
  exact ⟨hpay, rfl, rfl, rfl, rfl, hok, hkr k hpay _⟩

end shot

end EtcdGrove
end Perennial
