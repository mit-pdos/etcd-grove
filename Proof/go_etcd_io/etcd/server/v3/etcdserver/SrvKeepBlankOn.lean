/- Lean-first (no Rocq counterpart).

# The data row's `blank` flip to `true` at `wal.Create`'s end (hNS H7, plan §3 item 8; 2026-12-09)

At `Create`'s end AU the slot's first row flips `blank` from `false` to `true` (Q-D 1), the data row with it:
`dataKeepF h dd false true` becomes `dataKeepF h dd true true`. `blank = true` excludes `dataLeftP`'s absent arms
(no `member`, no `snap`), which the row's durable spine `osSpineDur jd [member, snap] J` (the row's at `e = true`)
rules out: its claims on `member` and `snap` are the row's (`osNames_overlap`), and every crash keeping their entries
below their committed bounds names the directories. The bound rises to the largest of the three.

Defs tier: lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvKeepDbOff

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Fs

section pure
variable [GooseExts]

/-- The claims' histories of the data directory are among `dataHs`. -/
theorem dataHs_cd (cd : DirCl) (ms : DataSub) {c : NamesH} (hc : c ∈ cd.hs) : c ∈ dataHs cd ms := by
  rcases ms with _ | ⟨jm, cm, _ | ⟨js, hs⟩⟩ <;> simp [dataHs, hc]

/-- The member directory's claims' histories are among `dataHs`. -/
theorem dataHs_cm (cd : DirCl) (jm : Ino) (cm : DirCl) (ss : Option (Ino × NamesH)) {c : NamesH}
    (hc : c ∈ cm.hs) : c ∈ dataHs cd (some (jm, cm, ss)) := by
  rcases ss with _ | ⟨js, hs⟩ <;> simp [dataHs, hc]

/-- (hNS H7, plan §3 item 8) **`blank := true` once `member` and `snap` are durable**: a crash keeping the entries
below `n'` keeps those below `n` (the shape at `blank = false`), and those of the claims on `member` (history `hm`)
and `snap` (`hs1`) below their bounds `n1`, `n2`, which name the directories in every such crash: the absent arms
are excluded. -/
theorem dataLeftH_blankOn (jd J1 J : Ino) (cd cm : DirCl) (ss : Option (Ino × NamesH)) (hm hs1 : NamesH)
    (n n1 n2 n' : Nat) (hn : n ≤ n') (hn1 : n1 ≤ n') (hn2 : n2 ≤ n')
    (hH : dataLeftH jd cd (some (J1, cm, ss)) n false)
    (hmIn : hm ∈ cd.hs) (hvm : ∀ K, cd.val jd K go!"member" = hm.valAfter jd K go!"member")
    (hc1 : backend.CrashLeaves hm jd go!"member" (· = some (.dir J1)) n1)
    (hsIn : hs1 ∈ cm.hs) (hvs : ∀ K, cm.val J1 K go!"snap" = hs1.valAfter J1 K go!"snap")
    (hc2 : backend.CrashLeaves hs1 J1 go!"snap" (· = some (.dir J)) n2) :
    dataLeftH jd cd (some (J1, cm, ss)) n' true := by
  intro K hK
  obtain ⟨h1, h2, h3⟩ := hH K (fun c hc y e E hm hy => hK c hc y e E hm (by omega))
  have hmem : cd.val jd K go!"member" = some (.dir J1) := by
    rw [hvm K]
    exact hc1 K (fun xe hxe hlt => hK hm (dataHs_cd cd _ hmIn) xe.1 xe.2.1 xe.2.2 hxe (by omega))
  have hsnap : cm.val J1 K go!"snap" = some (.dir J) := by
    rw [hvs K]
    exact hc2 K (fun xe hxe hlt => hK hs1 (dataHs_cm cd J1 cm ss hsIn) xe.1 xe.2.1 xe.2.2 hxe (by omega))
  refine ⟨h1, h2, ?_⟩
  rcases h3 with ⟨h3, -⟩ | ⟨jm, cm', ss', hms, hjm, h4, h5, h6⟩
  · rw [hmem] at h3; cases h3
  simp only [Option.some.injEq, Prod.mk.injEq] at hms
  obtain ⟨rfl, rfl, rfl⟩ := hms
  refine .inr ⟨J1, cm, ss, rfl, hjm, h4, h5, ?_⟩
  rcases h6 with ⟨h6, -⟩ | h6
  · rw [hsnap] at h6; cases h6
  · exact .inr h6

end pure

section blankOn
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {E : CoPset}

/-- (hNS H7, item 8) **A directory's claims at a name, with its history among the claims'** (`DirCl.own_at`, and
the claim's history in `c.hs`). -/
theorem DirCl.own_at' (j : Ino) (q : Qp) (c : DirCl) (b : GoString) :
    DirCl.own (GF := GF) j q c ⊢ ∃ (N : NameSet) (hh : NamesH),
      ⌜N.Mem b ∧ hh ∈ c.hs ∧ ∀ K, c.val j K b = hh.valAfter j K b⌝ ∗
      osNames j N (DFrac.own q) hh ∗ (osNames j N (DFrac.own q) hh -∗ DirCl.own j q c) := by
  cases c with
  | whole h =>
    iintro H
    icases (DirCl.own_whole' j q h).1 $$ H with H
    iexists .except [], h
    iframe H
    isplitr
    · ipureintro; exact ⟨by simp [NameSet.Mem], by simp [DirCl.hs], fun K => rfl⟩
    iintro H; iapply (DirCl.own_whole' j q h).2; iexact H
  | split x h1 h2 =>
    iintro H
    icases (DirCl.own_split j q x h1 h2).1 $$ H with ⟨H1, H2⟩
    by_cases hx : b = x
    · iexists .only [x], h1
      iframe H1
      isplitr
      · ipureintro; exact ⟨by simp [NameSet.Mem, hx], by simp [DirCl.hs], fun K => by simp [DirCl.val, hx]⟩
      iintro H1; iapply (DirCl.own_split j q x h1 h2).2; iframe H1 H2
    · iexists .except [x], h2
      iframe H2
      isplitr
      · ipureintro; exact ⟨by simp [NameSet.Mem, hx], by simp [DirCl.hs], fun K => by simp [DirCl.val, hx]⟩
      iintro H2; iapply (DirCl.own_split j q x h1 h2).2; iframe H1 H2

/-- (hNS H7, item 8) **A durable name's claim is a directory's claim on it**: the spine's claim on `b` (discarded,
`.only [b]`) and the claims `c` of the directory agree: the claim of `c` holding `b` has the spine's history. -/
theorem DirCl.spine_agree (R : Roots) (j : Ino) (q : Qp) (c : DirCl) (b : GoString) (hm : NamesH) (hE : ↑osShN ⊆ E) :
    ⊢ osSharedInv (GF := GF) R -∗ osNames j (.only [b]) DFrac.discard hm -∗ DirCl.own j q c ={E}=∗
      ⌜hm ∈ c.hs ∧ ∀ K, c.val j K b = hm.valAfter j K b⌝ ∗ DirCl.own j q c := by
  iintro #Hsi #Hd H
  icases DirCl.own_at' j q c b $$ H with ⟨%N, %hh, ⟨%hb, %hin, %hv⟩, H, Hc⟩
  imod osNames_overlap R j _ N _ _ hm hh b (by simp [NameSet.Mem]) hb hE $$ Hsi Hd H with ⟨⟨%-, %he⟩, -, H⟩
  subst he
  imodintro
  isplitr
  · ipureintro; exact ⟨hin, hv⟩
  iapply Hc; iexact H

/-- (hNS H7, item 8) **The member directory's claims in the sub-claims at `e = true`**: borrowed and given back. -/
theorem dataSubRow_true_cm (q : Qp) (jm : Ino) (cm : DirCl) (ss : Option (Ino × NamesH)) :
    dataSubRow (GF := GF) true q (some (jm, cm, ss)) ⊢
      DirCl.own jm q cm ∗ (DirCl.own jm q cm -∗ dataSubRow true q (some (jm, cm, ss))) := by
  rcases ss with _ | ⟨js, hs⟩
  · simp only [dataSubRow, dataSubClaims]
    iintro H
    iframe H
    iintro H; iexact H
  · simp only [dataSubRow]
    iintro ⟨H, Hs⟩
    iframe H
    iintro H; iframe H Hs

/-- (hNS H7, plan §3 item 8) **The data row's `blank` flip to `true` at `Create`'s end**: the row at `blank = false`,
`e = true`, with the slot's durable spine `member/snap` from the data directory's root `jd0` (`dd`'s), is the row at
`blank = true` (`dataLeftH_blankOn`, at the largest of the bounds). -/
theorem dataKeepF_blankOn (h : WalH GF) (dd : GoString) (γc γo γoq γk γdr : GName) (R : Roots) (jd0 J : Ino)
    (hE : ↑osShN ⊆ E) (hR : RootsOk h.R) (hjd : (dd, jd0) ∈ h.R) :
    ⊢ (letI := h.ext; letI := h.semOk; letI := h.has; iprop(
      osSharedInv R -∗ osSpineDur jd0 [go!"member", go!"snap"] J -∗ dataKeepF h dd false true γc γo γoq γk γdr ={E}=∗
        dataKeepF h dd true true γc γo γoq γk γdr)) := by
  try simp only []
  letI := h.ext; letI := h.semOk; letI := h.has
  unfold dataKeepF
  simp only [osSpineDur]
  iintro #Hsi #Hsp Hrow
  icases Hrow with ⟨%jd, %cd, %ms, %n, %Dd, ⟨%hjd', %hne, %hcl, %hlen, %hH⟩, Hcd, Hms, #Hn, Hdr, -⟩
  have hj := roots_root_unique h.R hR dd jd jd0 hjd' hjd
  subst hj
  icases Hsp with ⟨%hm, %J1, #Hm, %-, #Hcm, %hs1, %J2, #Hs1, %-, #Hcs, %hJ⟩
  subst hJ
  imod DirCl.spine_agree R jd _ cd go!"member" hm hE $$ Hsi Hm Hcd with ⟨⟨%hmIn, %hvm⟩, Hcd⟩
  unfold backend.nameCrash
  icases Hcm with ⟨%n1, #Hn1, %hc1⟩
  icases Hcs with ⟨%n2, #Hn2, %hc2⟩
  -- the row's `member` is `J1` (the view keeping every entry)
  have hJ1 : cd.val jd (fun _ => True) go!"member" = some (.dir J1) := by
    rw [hvm]; exact hc1 _ (fun _ _ _ => trivial)
  obtain ⟨-, -, hP⟩ := hH (fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
  rcases hP with ⟨hn0, -⟩ | ⟨jm, cm, ss, hms, hjm, -⟩
  · rw [hJ1] at hn0; cases hn0
  rw [hJ1] at hjm
  cases hjm
  subst hms
  icases dataSubRow_true_cm _ J1 cm ss $$ Hms with ⟨Hcmo, Hback⟩
  imod DirCl.spine_agree R J1 _ cm go!"snap" hs1 hE $$ Hsi Hs1 Hcmo with ⟨⟨%hsIn, %hvs⟩, Hcmo⟩
  ihave Hms := Hback $$ Hcmo
  have key : ∀ n', n ≤ n' → n1 ≤ n' → n2 ≤ n' → dataLeftH jd cd (some (J1, cm, ss)) n' true :=
    fun n' a b c => dataLeftH_blankOn jd J1 J2 cd cm ss hm hs1 n n1 n2 n' a b c hH hmIn hvm hc1 hsIn hvs hc2
  simp only [dataDbRow]
  imodintro
  by_cases h1 : n ≤ n1
  · by_cases h2 : n1 ≤ n2
    · iexists jd, cd, some (J1, cm, ss), n2, Dd
      iframe Hcd Hms Hn2 Hdr
      ipureintro; exact ⟨hjd', hne, hcl, hlen, key n2 (by omega) h2 (Nat.le_refl _)⟩
    · iexists jd, cd, some (J1, cm, ss), n1, Dd
      iframe Hcd Hms Hn1 Hdr
      ipureintro; exact ⟨hjd', hne, hcl, hlen, key n1 h1 (Nat.le_refl _) (by omega)⟩
  · by_cases h2 : n ≤ n2
    · iexists jd, cd, some (J1, cm, ss), n2, Dd
      iframe Hcd Hms Hn2 Hdr
      ipureintro; exact ⟨hjd', hne, hcl, hlen, key n2 h2 (by omega) (Nat.le_refl _)⟩
    · iexists jd, cd, some (J1, cm, ss), n, Dd
      iframe Hcd Hms Hn Hdr
      ipureintro; exact ⟨hjd', hne, hcl, hlen, key n (Nat.le_refl _) (by omega) (by omega)⟩

/-- (hNS H7, (d)+F1 amendment (t), the `e` flip's data row) **The data row raised to `blank || true`** at the flip,
whatever the WAL row's flag (`dataKeepF_blankOn` at `false`), from the row's durable spine and code's shared
invariant. -/
theorem dataKeepF_raiseE (h : WalH GF) (dd : GoString) (blank : Bool) (γc γo γoq γk γdr : GName) (R : Roots) (jd0 J : Ino)
    (hE : ↑osShN ⊆ E) (hR : RootsOk h.R) (hjd : (dd, jd0) ∈ h.R) :
    ⊢ (letI := h.ext; letI := h.semOk; letI := h.has; iprop(
      osSharedInv R -∗ osSpineDur jd0 [go!"member", go!"snap"] J -∗ dataKeepF h dd blank true γc γo γoq γk γdr ={E}=∗
        dataKeepF h dd (blank || true) true γc γo γoq γk γdr)) := by
  cases blank
  · exact dataKeepF_blankOn h dd γc γo γoq γk γdr R jd0 J hE hR hjd
  · letI := h.ext; letI := h.semOk; letI := h.has
    iintro - - H
    imodintro
    iexact H

/-- (hNS H7, (d)+F1 amendment (t)) **From the backend's move on, the data row lowers to any flag** (`srvKeepAt`'s
`.first` row holds it at `blank || e`): at `e = true` the db row is `True` and `dataLeftH` lowers by
`dataLeftH_blankOff`. F0e's crash law reads the row at the WAL row's `blank`. -/
theorem dataKeepF_eLower (h : WalH GF) (dd : GoString) (b : Bool) (γc γo γoq γk γdr : GName) :
    dataKeepF h dd true true γc γo γoq γk γdr ⊢ dataKeepF h dd b true γc γo γoq γk γdr := by
  cases b
  · letI := h.ext; letI := h.semOk; letI := h.has
    unfold dataKeepF
    iintro ⟨%jd, %cd, %ms, %n, %Dd, ⟨%hjd, %hne, %hcl, %hlen, %hH⟩, Hcd, Hms, #Hn, Hdr, -⟩
    iexists jd, cd, ms, n, Dd
    iframe Hcd Hms Hn Hdr
    isplitr
    · ipureintro; exact ⟨hjd, hne, hcl, hlen, dataLeftH_blankOff jd cd ms n n true (Nat.le_refl n) hH⟩
    unfold dataDbRow; ipureintro; trivial
  · iintro H; iexact H

end blankOn
