/-
Proof of `Spec/go_etcd_io/etcd/client/pkg/v3/types/NewURLsMap.lean`: `parse`, then `NewURLs` of each name's
strings; after `i` names, the result maps the first `i` of the range. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.NewURLsMap
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.NewURLs
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.parse

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

/-- What the result holds for a name: its URLs. -/
def types.urlsEntry (es : List (GoString × GoString)) (n : GoString) (sl : GoSlice) : IProp GF :=
  iprop(∃ us : List _root_.Perennial.net.url.URL, sl ↦* us ∗
    ⌜us.length = (types.urlsAt es n).length ∧ ∀ u ∈ us, ∃ s ∈ types.urlsAt es n, types.parsedPeerURL s u⌝)

theorem types.NewURLsMap.wp_proof
    (hParse : types.parse.spec (GF := GF) (hG := hG))
    (hNew : types.NewURLs.spec (GF := GF) (hG := hG)) :
    types.NewURLsMap.spec (GF := GF) (hG := hG) := by
  intro es Hok Hlen
  have hok : ∀ e ∈ es, types.entryOk e := fun e he =>
    ⟨(Hok e he).1, (Hok e he).2.1, types.plainPeerURL_noComma _ (Hok e he).2.2⟩
  wp_start
  try wp_auto
  wp_apply hParse es hok Hlen $$ Hpkg as %mp %M ⟨Hm, Hs, %hdom⟩
  try wp_auto
  wp_apply wp_map_make1 (K := GoString) (V := GoSlice) go.string go_etcd_io.etcd.client.pkg.v3.types.URLs.ty as %out Hout
  try wp_auto
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply (wp_map_for_range (K := GoString) (V := GoSlice) (fun keys i => iprop(
    ∃ (nm : GoString) (ss : GoSlice) (M' : GMap GoString GoSlice),
      "name" ∷ name_ptr ↦ nm ∗ "urls" ∷ urls_ptr ↦ ss ∗ "cl" ∷ cl_ptr ↦ out ∗
      "Hout" ∷ out ↦$ M' ∗
      "Hs" ∷ ([∗map] n ↦ sl ∈ M, sl ↦* types.urlsAt es n) ∗
      "Hus" ∷ ([∗map] n ↦ sl ∈ M', types.urlsEntry es n sl) ∗
      "%Hi" ∷ ⌜0 ≤ i ∧ ∀ n, (M'.lookup n).isSome ↔ n ∈ keys.take i.toNat⌝))
    _ _ _ mp M (DFrac.own 1)) $$ Hm
  iintro %keys ⟨%hkeys, %hlen, %hnd⟩
  isplitl [name urls cl Hout Hs]
  · iexists _, _, ∅
    iframe
    isplitl
    · iapply BigSepM.bigSepM_empty.2; itrivial
    ipureintro
    exact ⟨Int.le_refl _, fun n => by simp⟩
  isplitr
  · imodintro
    iintro %i %key %v ⟨%hk, %hv⟩ HP
    iNamed HP
    obtain ⟨hi0, hdom'⟩ := Hi
    have hkin : key ∈ es.map (·.1) := (hdom key).1 (by rw [show M.lookup key = some v from hv]; rfl)
    try wp_auto
    icases (BigSepM.bigSepM_lookup_acc (M := GMap GoString) (m := M) (i := key) (x := v)
      (Φ := fun n sl => iprop(sl ↦* types.urlsAt es n)) hv).1 $$ Hs with ⟨Hv, Hs⟩
    wp_apply hNew v (DFrac.own 1) (types.urlsAt es key) (types.urlsAt_ne_nil es key hkin)
      (fun s hs => (Hok _ (types.urlsAt_mem es key s hs)).2.2) $$ [$Hpkg $Hv] as %us %uvs ⟨Hv, Hu, %hu⟩
    ihave Hs := Hs $$ Hv
    try wp_auto
    wp_apply wp_mapInsert (K := GoString) (V := GoSlice) _ out M' key us $$ [$Hout] as Hout
    try wp_auto
    unfold forMapPostcondition
    iright; ileft
    isplitr
    · ipureintro; rfl
    have hnew : M'.lookup key = none := by
      cases h : M'.lookup key with
      | none => rfl
      | some x =>
        exfalso
        have hm := (hdom' key).1 (by rw [h]; rfl)
        obtain ⟨a, ha⟩ := List.getElem?_of_mem hm
        rw [List.getElem?_take] at ha
        split at ha
        · have h1 := (List.getElem?_eq_some_iff.1 ha)
          have h2 := (List.getElem?_eq_some_iff.1 hk)
          have := (List.getElem_inj hnd).1 (h1.2.trans h2.2.symm)
          omega
        · cases ha
    iexists _, _, _
    iframe name urls cl Hout Hs
    isplitl
    · iapply (BigSepM.bigSepM_insert (M := GMap GoString) (m := M') (i := key) (x := us)
        (Φ := fun n sl => types.urlsEntry es n sl) hnew).2
      iframe Hus
      unfold types.urlsEntry
      iexists uvs
      iframe Hu
      ipureintro; exact hu
    ipureintro
    refine ⟨by omega, fun n => ?_⟩
    rw [show (i + 1).toNat = i.toNat + 1 by omega, List.take_add_one, hk, List.mem_append, ← hdom' n]
    by_cases hn : key = n
    · subst hn; simp [GMap.lookup_insert]
    · rw [GMap.lookup_insert_ne _ _ hn]; simp [Ne.symm hn]
  iintro HP -
  iNamed HP
  try wp_auto
  iapply HΦ
  iframe Hout
  isplitl
  · unfold types.urlsEntry
    iexact Hus
  ipureintro
  intro n
  rw [Hi.2 n, ← hdom n, ← hkeys n, ← hlen]
  simp

end proof

end EtcdGrove
end Perennial
