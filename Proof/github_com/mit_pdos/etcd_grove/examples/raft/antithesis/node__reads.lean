/-
Lean-first (no Rocq counterpart). #33 parity B1: the proof of
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/node__reads.lean`: each read state is
reported (`read`), the first after the pending cause (`reportCause`), which is then cleared.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RangeRo
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessPersist
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__reads
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__reportCause
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__emit
public import Proof.ReceiptTactics
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.SpecsB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.KillSteps
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessReportB2

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

attribute [-instance] pure_wp_slice_for_range

/-- The reports still due before the `i`-th read state, with the cause `o'` still pending. -/
def readsLeft (γr : GName) (nm : AntCheck.Str) (rss : List ReadStateM) (i : Nat)
    (o' : Option AntCheck.Event) (Q : IProp GF) : IProp GF :=
  reports γr ((if rss = [] then [] else o'.toList).map (atNode nm)) (readsAfter γr nm (rss.drop i) Q)

theorem readsLeft_step (γr : GName) (nm : AntCheck.Str) (rss : List ReadStateM) (i : Nat)
    (o' : Option AntCheck.Event) (Q : IProp GF) (r : ReadStateM) (hr : rss[i]? = some r) :
    readsLeft γr nm rss i o' Q =
      reports γr (o'.toList.map (atNode nm))
        (iprop(⧗ 2 -∗ reports γr [atNode nm (readEvM r)] (readsLeft γr nm rss (i + 1) none Q))) := by
  have hi : i < rss.length := (List.getElem?_eq_some_iff.1 hr).1
  have hne : rss ≠ [] := by intro h; simp [h] at hi
  have hr' : rss[i] = r := (List.getElem?_eq_some_iff.1 hr).2
  unfold readsLeft
  rw [if_neg hne, if_neg hne, List.drop_eq_getElem_cons hi, hr']
  rfl

theorem node.reads.wp_proof (wp_reportCause : node.reportCause.spec (GF := GF) (hG := hG))
    (wp_emit : node.emit.spec (GF := GF) (hG := hG)) :
    node.reads.spec (GF := GF) (hG := hG) := by
  intro c γ n j rd rss cl o Q
  wp_start as ⟨#Hc, #Hn, Hok, #Hrs, Hcl, Hpc, Hrep⟩
  ihave #Hrs' := Hrs
  iunfold readStatesPts at Hrs'
  icases Hrs' with ⟨%vs, #Hvs, #Hb⟩
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hb
  wp_auto
  wp_apply (wp_slice_range_ro (V := ReadState) _ rd.ReadStates' vs DFrac.discard _
    (fun i => iprop(∃ (cl' : Loc) (o' : Option AntCheck.Event) (v : ReadState),
      n_ptr ↦ n ∗ rs_ptr ↦ v ∗ emitOk n ∗ n.[H.node, go!"cause"] ↦ cl' ∗ pendingCause cl' o' ∗
      readsLeft γ.strm (AntSim.nameOf (AntSim.nodeId j)) rss i o' Q ∗
      ⌜(i = 0 → cl' = cl ∧ o' = o) ∧ (0 < i → cl' = null ∧ o' = none)⌝))) $$ Hvs [n rs Hok Hcl Hpc Hrep]
  · iexists cl, o, _
    rw [show readsLeft (GF := GF) γ.strm (AntSim.nameOf (AntSim.nodeId j)) rss 0 o Q =
      reports γ.strm ((if rss = [] then [] else o.toList).map (atNode (AntSim.nameOf (AntSim.nodeId j))))
        (readsAfter γ.strm (AntSim.nameOf (AntSim.nodeId j)) rss Q) by unfold readsLeft; rw [List.drop_zero]]
    iframe
    ipureintro; exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (Nat.lt_irrefl 0)⟩
  · imodintro
    iintro %i %x %hx ⟨%cl', %o', %v, n, rs, Hok, Hcl, Hpc, Hrep, %Hi⟩ Hvs
    have hi : i < rss.length := by have := (List.getElem?_eq_some_iff.1 hx).1; omega
    obtain ⟨r, hr⟩ : ∃ r, rss[i]? = some r := ⟨_, List.getElem?_eq_getElem hi⟩
    ihave ⟨%Hidx, #Hctx⟩ := BigSepL2.bigSepL2_lookup
      (Φ := fun _ v st => iprop(⌜v.Index' = st.Index'⌝ ∗ v.RequestCtx' ↦*□ st.RequestCtx')) hx hr $$ Hb
    rw [readsLeft_step _ _ rss i o' Q r hr]
    wp_take_receipt as Hr1
    wp_apply +noauto wp_reportCause c γ n j cl' o' _ $$ [$Hpkg $Hc $Hn $Hok $Hcl $Hpc $Hrep] as ⟨Hok, Hcl, Hrep⟩
    try wp_auto
    wp_apply +noauto wp_bytes_to_string x.RequestCtx' r.RequestCtx' DFrac.discard $$ [$Hctx] as -
    wp_take_receipt as Hr2
    ihave Hrep := Hrep $$ [Hr1 Hr2]
    · iapply (receipt_add (GF := GF) 1 1).2
      iframe Hr1 Hr2
    wp_apply wp_emit c γ n j _ (readEvM r) _ $$ [$Hpkg $Hc $Hn $Hok Hrep «$a0»] as ⟨Hok, Hrep⟩
    · iframe Hrep
      iunfold eventOwn
      iexists _
      iframe
      simp only [readEvM, AntCheck.fieldRO, AntCheck.fieldIs, AntCheck.fieldZ, AntCheck.fieldRel]
      isplitr
      · ipureintro
        refine ⟨trivial, trivial, trivial, ?_⟩
        simp only [AntCheck.hasBit, AntCheck.fB, AntCheck.fA, AntCheck.fBy, AntCheck.fRole, AntCheck.fTerm,
          AntCheck.fVote, AntCheck.fCommit, AntCheck.fFirst, AntCheck.fLastIndex, AntCheck.fLastTerm,
          AntCheck.fApplied, AntCheck.fSnap, AntCheck.fW, AntCheck.fMore, AntCheck.fIndex, AntCheck.fCtx, Hidx]
        decide
      simp only [AntCheck.hasBit, AntCheck.fEntries, AntCheck.fVoters, AntCheck.fOutgoing, AntCheck.fMsg,
        AntCheck.fCause]
      ipureintro; decide
    try wp_auto
    isplitr
    · ipureintro; rfl
    iframe
    isplitr
    · iunfold pendingCause; ileft; ipureintro; exact ⟨rfl, rfl⟩
    ipureintro; exact ⟨fun h => absurd h (Nat.succ_ne_zero i), fun _ => ⟨rfl, rfl⟩⟩
  iintro ⟨%cl', %o', %v, n, rs, Hok, Hcl, Hpc, Hrep, %Hi⟩ Hvs
  try wp_auto
  iapply HΦ
  iframe Hok Hrs
  have hdrop : rss.drop vs.length = [] := by rw [Hl]; simp
  by_cases hr : rss = []
  · subst hr
    have hv : vs = [] := List.length_eq_zero_iff.1 (by simpa using Hl)
    subst hv
    obtain ⟨rfl, rfl⟩ := Hi.1 rfl
    rw [if_pos rfl]
    iframe Hcl Hpc
    rw [show readsLeft (GF := GF) γ.strm (AntSim.nameOf (AntSim.nodeId j)) [] [].length o' Q = Q by
      unfold readsLeft; simp [readsAfter, reports]]
    iexact Hrep
  · have hpos : 0 < vs.length := by
      rw [Hl]; exact List.length_pos_iff.2 hr
    obtain ⟨rfl, rfl⟩ := Hi.2 hpos
    rw [if_neg hr]
    iframe Hcl
    have : readsLeft (GF := GF) γ.strm (AntSim.nameOf (AntSim.nodeId j)) rss vs.length none Q = Q := by
      unfold readsLeft; rw [hdrop]; split <;> rfl
    rw [this]
    iexact Hrep

/-! ## B2: kill-aware (`node.reads.specB2`) -/

theorem readsAfterB2_cons (γr : GName) (nm : AntCheck.Str) (Q : List ReadStateM → IProp GF) (d : Bool)
    (f : w64) (r : ReadStateM) (rs : List ReadStateM) :
    readsAfterB2 γr nm Q d f (r :: rs) =
      if (emitStep d f).1 then
        iprop(⧗ 2 -∗ reports γr [atNode nm (readEvM r)]
          (readsAfterB2 γr nm Q (emitStep d f).2.1 (emitStep d f).2.2 rs))
      else Q (r :: rs) := by
  rw [readsAfterB2]

theorem readsAfterB2_dead (γr : GName) (nm : AntCheck.Str) (Q : List ReadStateM → IProp GF) (f : w64) :
    ∀ l, readsAfterB2 (GF := GF) γr nm Q true f l = Q l
  | [] => by rw [readsAfterB2]
  | r :: rs => by rw [readsAfterB2_cons, emitStepR_dead]; rfl

/-- `reads`' loop state before the `i`-th read state: alive, the reports still due (the cause `o'` still
pending); dead, the caller's state at the death. -/
def readsLeftB2 (γr : GName) (nm : AntCheck.Str) (Q : List ReadStateM → IProp GF) (rss : List ReadStateM)
    (i : Nat) (o' : Option AntCheck.Event) (d : Bool) (f : w64) : IProp GF :=
  if d then iprop(∃ k : Nat, Q (rss.drop k)) else
  if rss = [] then Q [] else
  if (causeStep o' false f).1 then
    reports γr (o'.toList.map (atNode nm))
      (readsAfterB2 γr nm Q (causeStep o' false f).2.1 (causeStep o' false f).2.2 (rss.drop i))
  else Q (rss.drop i)

theorem node.reads.wp_proofB2 (wp_reportCause : node.reportCause.specB2 (GF := GF) (hG := hG))
    (wp_emit : node.emit.specB2 (GF := GF) (hG := hG)) :
    node.reads.specB2 (GF := GF) (hG := hG) := by
  intro c γ n j rd rss cl o Q dead fuse
  wp_start as ⟨#Hc, #Hn, Hk, #Hrs, Hcl, Hpc, Hrep⟩
  ihave #Hrs' := Hrs
  iunfold readStatesPts at Hrs'
  icases Hrs' with ⟨%vs, #Hvs, #Hb⟩
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hb
  ihave Hrep : readsLeftB2 (GF := GF) γ.strm (AntSim.nameOf (AntSim.nodeId j)) Q rss 0 o dead fuse $$ [Hrep]
  · unfold readsLeftB2
    cases dead
    · simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero]
      iexact Hrep
    · simp only [↓reduceIte]
      iexists 0
      rw [List.drop_zero]
      by_cases hr : rss = []
      · rw [if_pos hr]; rw [hr]; iexact Hrep
      rw [if_neg hr]
      obtain ⟨hd2, hd3⟩ := causeStepR_dead o fuse
      rw [hd2, hd3, readsAfterB2_dead]
      cases o with
      | none =>
        rw [causeStepR_none]
        simp only [↓reduceIte, Option.toList, List.map_nil, reports]
        iexact Hrep
      | some e =>
        rw [causeStepR_some, emitStepR_dead]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexact Hrep
  wp_auto
  wp_apply (wp_slice_range_ro (V := ReadState) _ rd.ReadStates' vs DFrac.discard _
    (fun i => iprop(∃ (cl' : Loc) (o' : Option AntCheck.Event) (v : ReadState) (d : Bool) (f : w64),
      n_ptr ↦ n ∗ rs_ptr ↦ v ∗ killOwn n d f ∗ n.[H.node, go!"cause"] ↦ cl' ∗ pendingCause cl' o' ∗
      readsLeftB2 γ.strm (AntSim.nameOf (AntSim.nodeId j)) Q rss i o' d f ∗
      ⌜(i = 0 → cl' = cl ∧ o' = o) ∧ (0 < i → cl' = null ∧ o' = none) ∧ (dead = true → d = true) ∧
        (uint.Z fuse = 0 → d = dead ∧ f = fuse)⌝))) $$ Hvs [n rs Hk Hcl Hpc Hrep]
  · iexists cl, o, _, dead, fuse
    iframe
    ipureintro; exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h (Nat.lt_irrefl 0), id, fun _ => ⟨rfl, rfl⟩⟩
  · imodintro
    iintro %i %x %hx ⟨%cl', %o', %v, %d, %f, n, rs, Hk, Hcl, Hpc, Hrep, %Hi⟩ Hvs
    have hi : i < rss.length := by have := (List.getElem?_eq_some_iff.1 hx).1; omega
    obtain ⟨r, hr⟩ : ∃ r, rss[i]? = some r := ⟨_, List.getElem?_eq_getElem hi⟩
    have hne : rss ≠ [] := by intro h; simp [h] at hi
    have hdrop : rss.drop i = r :: rss.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi, (List.getElem?_eq_some_iff.1 hr).2]
    ihave ⟨%Hidx, #Hctx⟩ := BigSepL2.bigSepL2_lookup
      (Φ := fun _ v st => iprop(⌜v.Index' = st.Index'⌝ ∗ v.RequestCtx' ↦*□ st.RequestCtx')) hx hr $$ Hb
    wp_take_receipt as Hr1
    cases d with
    | true =>
      ihave Hpre : (if (causeStep o' true f).1 then reports γ.strm (o'.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j))))
          (emp : IProp GF) else emp) $$ []
      · cases o' with
        | none =>
          rw [causeStepR_none]; simp only [↓reduceIte, Option.toList, List.map_nil, reports]; iempintro
        | some e => rw [causeStepR_some, emitStepR_dead]; simp only [Bool.false_eq_true, ↓reduceIte]; iempintro
      wp_apply +noauto wp_reportCause c γ n j cl' o' emp true f $$ [$Hpkg $Hc $Hn $Hk $Hcl $Hpc $Hpre]
        as ⟨Hk, Hcl, -⟩
      obtain ⟨hc2, hc3⟩ := causeStepR_dead o' f
      rw [hc2, hc3]
      try wp_auto
      wp_apply +noauto wp_bytes_to_string x.RequestCtx' r.RequestCtx' DFrac.discard $$ [$Hctx] as -
      wp_take_receipt as Hr2
      ihave Hpre2 : (if (emitStep true f).1 then reports γ.strm [atNode (AntSim.nameOf (AntSim.nodeId j)) (readEvM r)] (emp : IProp GF)
          else emp) $$ []
      · rw [emitStepR_dead]; simp only [Bool.false_eq_true, ↓reduceIte]; iempintro
      wp_apply wp_emit c γ n j _ (readEvM r) _ true f $$ [$Hpkg $Hc $Hn $Hk Hpre2 «$a0»] as %b ⟨Hk, -, -⟩
      · iframe Hpre2
        iunfold eventOwn
        iexists _
        iframe
        simp only [readEvM, AntCheck.fieldRO, AntCheck.fieldIs, AntCheck.fieldZ, AntCheck.fieldRel]
        isplitr
        · ipureintro
          refine ⟨trivial, trivial, trivial, ?_⟩
          simp only [AntCheck.hasBit, AntCheck.fB, AntCheck.fA, AntCheck.fBy, AntCheck.fRole, AntCheck.fTerm,
            AntCheck.fVote, AntCheck.fCommit, AntCheck.fFirst, AntCheck.fLastIndex, AntCheck.fLastTerm,
            AntCheck.fApplied, AntCheck.fSnap, AntCheck.fW, AntCheck.fMore, AntCheck.fIndex, AntCheck.fCtx, Hidx]
          decide
        simp only [AntCheck.hasBit, AntCheck.fEntries, AntCheck.fVoters, AntCheck.fOutgoing, AntCheck.fMsg,
          AntCheck.fCause]
        ipureintro; decide
      rw [emitStepR_dead]
      try wp_auto
      isplitr
      · ipureintro; rfl
      iframe Hvs
      iexists null, none, _, true, f
      iframe
      isplitr
      · iunfold pendingCause; ileft; ipureintro; exact ⟨rfl, rfl⟩
      isplitl [Hrep]
      · iExactEq Hrep; simp only [readsLeftB2, ↓reduceIte]
      ipureintro
      exact ⟨fun h => absurd h (Nat.succ_ne_zero i), fun _ => ⟨rfl, rfl⟩, fun _ => rfl, Hi.2.2.2⟩
    | false =>
      have hR : readsLeftB2 (GF := GF) γ.strm (AntSim.nameOf (AntSim.nodeId j)) Q rss i o' false f =
          (if (causeStep o' false f).1 then reports γ.strm (o'.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j))))
            (readsAfterB2 γ.strm (AntSim.nameOf (AntSim.nodeId j)) Q (causeStep o' false f).2.1 (causeStep o' false f).2.2
              (r :: rss.drop (i + 1)))
          else Q (r :: rss.drop (i + 1))) := by
        unfold readsLeftB2; rw [if_neg hne, hdrop]; rfl
      have hdead : dead = false := by
        cases hdd : dead
        · rfl
        · have := Hi.2.2.1 hdd; cases this
      by_cases hcs : (causeStep o' false f).1 = true
      · have hc2 := causeStepR_rec hcs
        ihave Hpre : (if (causeStep o' false f).1 then reports γ.strm (o'.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j))))
            (readsAfterB2 γ.strm (AntSim.nameOf (AntSim.nodeId j)) Q false (causeStep o' false f).2.2 (r :: rss.drop (i + 1))) else emp)
            $$ [Hrep]
        · iExactEq Hrep; rw [hR, if_pos hcs, if_pos hcs, hc2]
        wp_apply +noauto wp_reportCause c γ n j cl' o' _ false f $$ [$Hpkg $Hc $Hn $Hk $Hcl $Hpc $Hpre]
          as ⟨Hk, Hcl, Hrep⟩
        ihave Hrep := ite_true_entR hcs $$ Hrep
        rw [hc2]
        rw [readsAfterB2_cons]
        try wp_auto
        wp_apply +noauto wp_bytes_to_string x.RequestCtx' r.RequestCtx' DFrac.discard $$ [$Hctx] as -
        wp_take_receipt as Hr2
        by_cases hes : (emitStep false (causeStep o' false f).2.2).1 = true
        · have he2 := emitStepR_rec hes
          ihave Hrep := ite_true_entR hes $$ Hrep
          ihave Hpre2 : (if (emitStep false (causeStep o' false f).2.2).1 then reports γ.strm
              [atNode (AntSim.nameOf (AntSim.nodeId j)) (readEvM r)]
              (readsAfterB2 γ.strm (AntSim.nameOf (AntSim.nodeId j)) Q (emitStep false (causeStep o' false f).2.2).2.1
                (emitStep false (causeStep o' false f).2.2).2.2 (rss.drop (i + 1))) else emp) $$ [Hrep Hr1 Hr2]
          · rw [if_pos hes]
            iapply Hrep
            iapply (receipt_add (GF := GF) 1 1).2
            iframe Hr1 Hr2
          wp_apply wp_emit c γ n j _ (readEvM r) _ false (causeStep o' false f).2.2
            $$ [$Hpkg $Hc $Hn $Hk Hpre2 «$a0»] as %b ⟨Hk, %Hb, Hrep⟩
          · iframe Hpre2
            iunfold eventOwn
            iexists _
            iframe
            simp only [readEvM, AntCheck.fieldRO, AntCheck.fieldIs, AntCheck.fieldZ, AntCheck.fieldRel]
            isplitr
            · ipureintro
              refine ⟨trivial, trivial, trivial, ?_⟩
              simp only [AntCheck.hasBit, AntCheck.fB, AntCheck.fA, AntCheck.fBy, AntCheck.fRole, AntCheck.fTerm,
                AntCheck.fVote, AntCheck.fCommit, AntCheck.fFirst, AntCheck.fLastIndex, AntCheck.fLastTerm,
                AntCheck.fApplied, AntCheck.fSnap, AntCheck.fW, AntCheck.fMore, AntCheck.fIndex, AntCheck.fCtx, Hidx]
              decide
            simp only [AntCheck.hasBit, AntCheck.fEntries, AntCheck.fVoters, AntCheck.fOutgoing, AntCheck.fMsg,
              AntCheck.fCause]
            ipureintro; decide
          subst Hb
          ihave Hrep := ite_true_entR hes $$ Hrep
          rw [he2]
          try wp_auto
          isplitr
          · ipureintro; rfl
          iframe Hvs
          iexists null, none, _, false, (emitStep false (causeStep o' false f).2.2).2.2
          iframe
          isplitr
          · iunfold pendingCause; ileft; ipureintro; exact ⟨rfl, rfl⟩
          isplitl [Hrep]
          · iExactEq Hrep
            unfold readsLeftB2
            rw [if_neg hne, causeStepR_none]
            simp only [Bool.false_eq_true, ↓reduceIte, Option.toList, List.map_nil, reports]
          ipureintro
          refine ⟨fun h => absurd h (Nat.succ_ne_zero i), fun _ => ⟨rfl, rfl⟩, (fun h => by rw [hdead] at h; cases h),
            fun h0 => ?_⟩
          obtain ⟨-, hf⟩ := Hi.2.2.2 h0
          subst hf
          rw [causeStepR_zero o' f h0]
          simp only
          rw [emitStepR_zero f h0]
          exact ⟨hdead.symm, rfl⟩
        · have hes' : (emitStep false (causeStep o' false f).2.2).1 = false := by simpa using hes
          have he2 := emitStepR_kill hes'
          ihave Hrep := ite_false_entR hes' $$ Hrep
          ihave Hpre2 : (if (emitStep false (causeStep o' false f).2.2).1 then reports γ.strm
              [atNode (AntSim.nameOf (AntSim.nodeId j)) (readEvM r)] (emp : IProp GF) else emp) $$ []
          · rw [if_neg (by simpa using hes')]; iempintro
          wp_apply wp_emit c γ n j _ (readEvM r) _ false (causeStep o' false f).2.2
            $$ [$Hpkg $Hc $Hn $Hk Hpre2 «$a0»] as %b ⟨Hk, -, -⟩
          · iframe Hpre2
            iunfold eventOwn
            iexists _
            iframe
            simp only [readEvM, AntCheck.fieldRO, AntCheck.fieldIs, AntCheck.fieldZ, AntCheck.fieldRel]
            isplitr
            · ipureintro
              refine ⟨trivial, trivial, trivial, ?_⟩
              simp only [AntCheck.hasBit, AntCheck.fB, AntCheck.fA, AntCheck.fBy, AntCheck.fRole, AntCheck.fTerm,
                AntCheck.fVote, AntCheck.fCommit, AntCheck.fFirst, AntCheck.fLastIndex, AntCheck.fLastTerm,
                AntCheck.fApplied, AntCheck.fSnap, AntCheck.fW, AntCheck.fMore, AntCheck.fIndex, AntCheck.fCtx, Hidx]
              decide
            simp only [AntCheck.hasBit, AntCheck.fEntries, AntCheck.fVoters, AntCheck.fOutgoing, AntCheck.fMsg,
              AntCheck.fCause]
            ipureintro; decide
          rw [he2]
          try wp_auto
          isplitr
          · ipureintro; rfl
          iframe Hvs
          iexists null, none, _, true, (emitStep false (causeStep o' false f).2.2).2.2
          iframe
          isplitr
          · iunfold pendingCause; ileft; ipureintro; exact ⟨rfl, rfl⟩
          isplitl [Hrep]
          · unfold readsLeftB2
            simp only [↓reduceIte]
            iexists i
            rw [hdrop]; iexact Hrep
          ipureintro
          refine ⟨fun h => absurd h (Nat.succ_ne_zero i), fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun h0 => ?_⟩
          exfalso
          obtain ⟨-, hf⟩ := Hi.2.2.2 h0
          subst hf
          rw [causeStepR_zero o' f h0] at hes'
          simp only at hes'
          rw [emitStepR_zero f h0] at hes'
          cases hes'
      · have hcs' : (causeStep o' false f).1 = false := by simpa using hcs
        have hc2 := causeStepR_kill hcs'
        ihave Hrep : Q (rss.drop i) $$ [Hrep]
        · iExactEq Hrep; rw [hR, if_neg hcs, hdrop]
        ihave Hpre : (if (causeStep o' false f).1 then reports γ.strm (o'.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j))))
            (emp : IProp GF) else emp) $$ []
        · rw [if_neg hcs]; iempintro
        wp_apply +noauto wp_reportCause c γ n j cl' o' emp false f $$ [$Hpkg $Hc $Hn $Hk $Hcl $Hpc $Hpre]
          as ⟨Hk, Hcl, -⟩
        rw [hc2]
        try wp_auto
        wp_apply +noauto wp_bytes_to_string x.RequestCtx' r.RequestCtx' DFrac.discard $$ [$Hctx] as -
        wp_take_receipt as Hr2
        ihave Hpre2 : (if (emitStep true (causeStep o' false f).2.2).1 then reports γ.strm
            [atNode (AntSim.nameOf (AntSim.nodeId j)) (readEvM r)] (emp : IProp GF) else emp) $$ []
        · rw [emitStepR_dead]; simp only [Bool.false_eq_true, ↓reduceIte]; iempintro
        wp_apply wp_emit c γ n j _ (readEvM r) _ true (causeStep o' false f).2.2
          $$ [$Hpkg $Hc $Hn $Hk Hpre2 «$a0»] as %b ⟨Hk, -, -⟩
        · iframe Hpre2
          iunfold eventOwn
          iexists _
          iframe
          simp only [readEvM, AntCheck.fieldRO, AntCheck.fieldIs, AntCheck.fieldZ, AntCheck.fieldRel]
          isplitr
          · ipureintro
            refine ⟨trivial, trivial, trivial, ?_⟩
            simp only [AntCheck.hasBit, AntCheck.fB, AntCheck.fA, AntCheck.fBy, AntCheck.fRole, AntCheck.fTerm,
              AntCheck.fVote, AntCheck.fCommit, AntCheck.fFirst, AntCheck.fLastIndex, AntCheck.fLastTerm,
              AntCheck.fApplied, AntCheck.fSnap, AntCheck.fW, AntCheck.fMore, AntCheck.fIndex, AntCheck.fCtx, Hidx]
            decide
          simp only [AntCheck.hasBit, AntCheck.fEntries, AntCheck.fVoters, AntCheck.fOutgoing, AntCheck.fMsg,
            AntCheck.fCause]
          ipureintro; decide
        rw [emitStepR_dead]
        try wp_auto
        isplitr
        · ipureintro; rfl
        iframe Hvs
        iexists null, none, _, true, (causeStep o' false f).2.2
        iframe
        isplitr
        · iunfold pendingCause; ileft; ipureintro; exact ⟨rfl, rfl⟩
        isplitl [Hrep]
        · unfold readsLeftB2
          simp only [↓reduceIte]
          iexists i
          iexact Hrep
        ipureintro
        refine ⟨fun h => absurd h (Nat.succ_ne_zero i), fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun h0 => ?_⟩
        exfalso
        obtain ⟨-, hf⟩ := Hi.2.2.2 h0
        subst hf
        rw [causeStepR_zero o' f h0] at hcs'
        cases hcs'
  iintro ⟨%cl', %o', %v, %d, %f, n, rs, Hk, Hcl, Hpc, Hrep, %Hi⟩ Hvs
  try wp_auto
  have hdrop : rss.drop vs.length = [] := by rw [Hl]; simp
  cases d with
  | true =>
    ihave Hrep : (∃ k : Nat, Q (rss.drop k)) $$ [Hrep]
    · iExactEq Hrep; simp only [readsLeftB2, ↓reduceIte]
    icases Hrep with ⟨%k, Hq⟩
    iapply HΦ $$ %true %f %k
    iframe Hk Hrs Hq
    isplitl [Hcl Hpc]
    · by_cases hr : rss = []
      · subst hr
        have hv : vs = [] := List.length_eq_zero_iff.1 (by simpa using Hl)
        subst hv
        obtain ⟨rfl, rfl⟩ := Hi.1 rfl
        rw [if_pos rfl]; iframe
      · have hpos : 0 < vs.length := by rw [Hl]; exact List.length_pos_iff.2 hr
        obtain ⟨rfl, rfl⟩ := Hi.2.1 hpos
        rw [if_neg hr]; iframe
    ipureintro
    exact ⟨fun h => Bool.noConfusion h, fun _ => rfl, Hi.2.2.2⟩
  | false =>
    iapply HΦ $$ %false %f %rss.length
    iframe Hk Hrs
    have hfin : uint.Z fuse = 0 → false = dead ∧ f = fuse := Hi.2.2.2
    have hdead : dead = false := by
      cases hdd : dead
      · rfl
      · have := Hi.2.2.1 hdd; cases this
    by_cases hr : rss = []
    · subst hr
      have hv : vs = [] := List.length_eq_zero_iff.1 (by simpa using Hl)
      subst hv
      obtain ⟨rfl, rfl⟩ := Hi.1 rfl
      rw [if_pos rfl]
      iframe
      isplitl [Hrep]
      · iExactEq Hrep; simp [readsLeftB2]
      ipureintro
      exact ⟨fun _ => rfl, (fun h => by rw [hdead] at h; cases h), hfin⟩
    · have hpos : 0 < vs.length := by rw [Hl]; exact List.length_pos_iff.2 hr
      obtain ⟨rfl, rfl⟩ := Hi.2.1 hpos
      rw [if_neg hr]
      iframe
      isplitl [Hrep]
      · iExactEq Hrep
        unfold readsLeftB2
        rw [if_neg hr, causeStepR_none, hdrop, List.drop_length]
        simp only [Bool.false_eq_true, ↓reduceIte, Option.toList, List.map_nil, reports, readsAfterB2]
      ipureintro
      exact ⟨fun _ => rfl, (fun h => by rw [hdead] at h; cases h), hfin⟩

end proof

end AntHarness
end EtcdGrove
end Perennial
