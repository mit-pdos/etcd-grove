module

public import Spec.container.list.List__insert
public import Proof.container.list.Path

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.list
open Iris Iris.BI Iris.ProofMode container.list

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [container.list.Assumptions]

theorem List.insert.wp_proof : List.insert.spec (GF := GF) (hG := hG) := by
  intro l xs e v hlen
  wp_start as ⟨Hlist, He⟩
  iunfold ownList at Hlist
  icases Hlist with ⟨%h, Hlen, Hpath⟩
  ihave %he := typedPointsto_not_null _ _ _ $$ He
  icases typedPointsto_split _ _ _ $$ He with He
  simp only [TypedPointsto.typedPointstoDef]
  iNamed He
  ihave %hf := path_fresh l _ _ xs e _ $$ Hpath next
  icases path_first l 1 _ _ xs $$ Hpath with ⟨Hedge, Hrestore⟩
  iunfold edge at Hedge
  icases Hedge with ⟨Ha, Hb⟩
  wp_auto
  iapply HΦ
  simp only [ownList, path, edge, List.length_cons]
  have hw : W64 ((xs.length + 1 : Nat) : Int) = W64 xs.length + W64 1 := by word
  rw [hw]
  iframe Hlen Ha prev list Value
  isplitr
  · ipureintro
    obtain ⟨hn, hr, -, hd, hm⟩ := h
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at hd hf ⊢
    exact ⟨hn, hr, hlen, ⟨⟨Ne.symm hf.1, hd.1⟩, hf.2, hd.2⟩, Ne.symm he, hm⟩
  iapply Hrestore $$ %e
  iframe next Hb

end Perennial.EtcdGrove.list
