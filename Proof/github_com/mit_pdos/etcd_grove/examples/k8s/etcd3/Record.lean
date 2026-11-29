/- Lean-first (no Rocq counterpart).

`Record.wp_proof`: `Record`'s two branches. A watch: the decoded events' last object (`decodeWEvents`, `lastObj`)
goes to the watch cache (`cache.putW`, no premise). Otherwise an answer with no error and a name goes to the
cache (`objOf`, `cache.put`, with the premise's `cachedObjOk`), then `tbl.done.Add(1)` (the counter in
`isCache`'s invariant, as `Apply`'s `done_add`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Record
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache__put
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.cache__putW
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.objOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.decodeWEvents
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.lastObj
public import Perennial.Spec.sync.atomic.Int64__Add
public import Perennial.Proof.sync.atomic.Link

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_etcd3

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode k8s
open github_com.mit_pdos.etcd_grove.examples.k8s.etcd3 (Input Output Obj)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]

set_option hygiene false in
/-- `tbl.done.Add(1)`: the counter in its invariant (`isCache`), any value (as `Apply`'s). -/
local macro "done_add" : tactic => `(tactic| (
  (try wp_auto)
  ihave #Htbl2 := Htbl
  iunfold isCacheB at Htbl2
  icases Htbl2 with ⟨-, -, #Hd⟩
  wp_apply_core sync.atomic.Int64.wp_Add _ (W64 1) $$ [] [-]
  · iPkgInit
  iinv Hd with ⟨%v, >Hv⟩ Hclose
  all_goals (try (exact fun _ _ => CoPset.mem_full))
  iapply fupd_mask_intro (show (∅ : CoPset) ⊆ ⊤ \ ↑cacheDoneN from Std.LawfulSet.empty_subset)
  iintro Hclose2
  inext
  iexists v
  iframe Hv
  iintro Hv
  imod Hclose2 with -
  imod Hclose $$ [Hv] with -
  · inext; iexists _; iexact Hv
  imodintro
  (try wp_auto)))

/-- `lastObj`'s object is one of an event that is not an error (K8-41, I1: `Record` caches it). -/
theorem lastObjL_mem {evs : List WEv} {o : Obj} (h : lastObjL evs = some o) : ∃ e ∈ evs, e.t ≠ 4 ∧ e.o = o := by
  unfold lastObjL at h
  rcases Option.map_eq_some_iff.1 h with ⟨e, he, rfl⟩
  have hm := List.mem_of_find?_eq_some he
  have hp := List.find?_some he
  simp only [decide_eq_true_eq] at hp
  exact ⟨e, List.mem_reverse.1 hm, hp.1, rfl⟩

theorem Record.wp_proof (wp_decodeWEvents : decodeWEvents.spec (GF := GF) (hG := hG))
    (wp_lastObj : lastObj.spec (GF := GF) (hG := hG))
    (wp_putW : cache.putW.spec (GF := GF) (hG := hG))
    (wp_objOf : objOf.spec (GF := GF) (hG := hG))
    (wp_put : cache.put.spec (GF := GF) (hG := hG)) :
    Record.spec (GF := GF) (hG := hG) := by
  intro c tbl B x y ho
  wp_start as ⟨#Htbl, Hobj⟩
  wp_auto
  wp_if_destruct
  · cases hW : y.WFailed'
    rotate_left
    · (try wp_auto)
      iapply HΦ; itrivial
    (try wp_auto)
    wp_apply wp_decodeWEvents as %sl %ok Hd
    rcases hd : decWEventsL y.WEvents' with _ | evs
    · icases Hd with %Hok
      subst Hok
      (try wp_auto)
      iapply HΦ; itrivial
    icases Hd with ⟨%Hok, Hw⟩
    subst Hok
    imod wevsOwnM_persist _ _ $$ Hw with #Hw
    (try wp_auto)
    wp_apply (wp_lastObj sl evs) $$ [Hw] as %o %ok2 %Hl
    · iexact Hw
    (try wp_auto)
    cases ok2
    · (try wp_auto)
      iapply HΦ; itrivial
    · (try wp_auto)
      have hrv : uint.nat o.ResourceVersion' < B := by
        obtain ⟨e, he, ht, rfl⟩ := lastObjL_mem (o := o) (by simpa using Hl)
        exact ho.2.1 Hif hW evs hd e he ht
      wp_apply (wp_putW c tbl B x.Client' o hrv)
      · iexact Htbl
      (try wp_auto)
      iapply HΦ; itrivial
  · by_cases hE : y.Err' = W64 0
    · rw [decide_eq_true hE]
      wp_auto
      by_cases hN : y.Name' = []
      · rw [hN]
        wp_auto
        done_add
        iapply HΦ; itrivial
      · simp only [decide_eq_false hN, Bool.not_false]
        wp_auto
        ispecialize Hobj $$ %(⟨Hif, hE, hN⟩ : x.Kind' ≠ W64 5 ∧ y.Err' = W64 0 ∧ y.Name' ≠ [])
        wp_apply (wp_objOf y) $$ []
        (try wp_auto)
        wp_apply (wp_put c tbl B x.Client' (objOfL y) (by simp only [objOfL]; exact ho.1)) $$ [Hobj]
        · iframe #; iexact Hobj
        (try wp_auto)
        done_add
        iapply HΦ; itrivial
    · rw [decide_eq_false hE]
      wp_auto
      done_add
      iapply HΦ; itrivial

end proof

end k8s_etcd3
end EtcdGrove
end Perennial
