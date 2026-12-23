/- Parsing a one-member initial cluster. Commas delimit entries. Only the
first equals sign separates the name and value. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.PkgInit
public import Perennial.Proof.strings.Link
public import Proof.os.ForLoeb
public import Perennial.Proof.github_com.mit_pdos.perennial.goose.model.strings.Base

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.restore
open github_com.mit_pdos.perennial.goose.model.strings (wp_string_len)
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Iris.Std

set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

private theorem commaIndex (name url : GoString) (hcomma : W8 44 ∉ name ++ url) :
    strings.indexAnyByte (name ++ go!"=" ++ url) go!"," = -1 := by
  apply strings.indexAnyByte_eq_neg
  intro j b hb hm
  have hh : b ∈ name ++ go!"=" ++ url := List.mem_of_getElem? hb
  change b ∈ [W8 44] at hm
  obtain rfl := List.mem_singleton.mp hm
  change W8 44 ∈ (name ++ [W8 61]) ++ url at hh
  simp only [List.mem_append, List.mem_singleton] at hh
  exact hcomma (List.mem_append.mpr (hh.imp_left (fun h => h.resolve_right (by decide))))

private theorem eqIndex (name url : GoString) (heq : W8 61 ∉ name) :
    internal.bytealg.index (name ++ go!"=" ++ url) go!"=" = (name.length : Int) := by
  change internal.bytealg.indexByte ((name ++ [W8 61]) ++ url) (W8 61) = _
  rw [List.append_assoc]
  apply internal.bytealg.indexByte_eq_of
  · rw [List.getElem?_append_right (by omega), Nat.sub_self]
    rfl
  · intro j hj he
    rw [List.getElem?_append_left hj] at he
    exact heq (List.mem_of_getElem? he)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
variable [go_etcd_io.etcd.client.pkg.v3.types.Assumptions]

theorem types.parse.wp_proofOne (name url : GoString) (hcomma : W8 44 ∉ name ++ url)
    (heq : W8 61 ∉ name) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types }}
      (App (Val (@! go_etcd_io.etcd.client.pkg.v3.types.parse)) (Val #(name ++ go!"=" ++ url)))
    {{ (mp : Loc) (sl : GoSlice), RET #mp;
       mp ↦$ ((∅ : GMap GoString GoSlice).insert name sl) ∗ sl ↦* [url] }} := by
  have hne : name ++ go!"=" ++ url ≠ go!"" := by
    change (name ++ [W8 61]) ++ url ≠ []
    simp
  wp_start
  ihave #Hdeps := isPkgInit_unfold_deps pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ Hpkg
  isimp only [isPkgInitDeps] at Hdeps
  icases Hdeps with ⟨-, #Hstr, -⟩
  wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := GoSlice)) as %mp Hmap
  wp_for_bind
  wp_for_step
  simp only [decide_eq_false hne, Bool.not_false, _root_.decide_true, ↓reduceIte]
  wp_auto
  wp_apply strings.wp_IndexAny $$ [$Hstr] as %i %hi
  have hv := hi (by decide)
  rw [commaIndex name url hcomma] at hv
  subst i
  wp_auto
  rw [decide_eq_false hne]
  wp_auto
  wp_apply strings.wp_Index $$ [$Hstr] as %hlen
  rw [eqIndex name url heq]
  specialize hlen (by decide)
  have hbound := hlen
  simp only [List.length_append, List.length_cons, List.length_nil] at hbound
  have hge : sint.Z (W64 0) ≤ sint.Z (W64 (name.length : Int)) := by word
  rw [decide_eq_true hge]
  wp_auto
  have hprefix : sint.nat (W64 (name.length : Int)) = name.length := by word
  have hle : sint.Z (W64 (name.length : Int)) ≤ ((name ++ go!"=" ++ url).length : Int) := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    word
  rw [ite_eq_left (And.intro (by decide : 0 ≤ sint.Z (W64 0)) (And.intro hge hle))]
  simp only [hprefix,
    Nat.sub_zero, List.drop_zero, List.append_assoc, List.take_left]
  wp_auto
  wp_apply wp_string_len as %_
  have hidx : sint.nat (W64 (name.length : Int) + W64 1) = name.length + 1 := by word
  have hsize : sint.nat (W64 ((name ++ (go!"=" ++ url)).length : Int)) = name.length + 1 + url.length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
    word
  rw [ite_eq_left (by simp only [List.length_append, List.length_cons, List.length_nil]; word),
    hidx, hsize, Nat.add_sub_cancel_left, ← List.drop_drop, List.drop_left]
  simp
  wp_auto
  wp_apply wp_map_lookup1 _ _ mp (∅ : GMap GoString GoSlice) name (DFrac.own 1) $$ [$Hmap] as Hmap
  wp_apply wp_slice_literal (V := GoString) [url]
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  wp_auto
  wp_apply wp_slice_append slice.nil [] _ [url] (DFrac.own 1)
    $$ [Hsl] as %out ⟨Hout, -, -⟩
  · isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    iexact Hsl
  wp_apply wp_mapInsert $$ Hmap as Hmap
  wp_for_post
  inext
  wp_for_step
  isimp only [List.nil_append] at Hout
  iapply HΦ
  iframe

end Perennial.EtcdGrove.restore
