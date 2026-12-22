/-
Lean-first (no Rocq counterpart).

# kvremote's encodings are read back from their bytes (kv scw, #84, 2026-12-06)

Every encoding of `Defs.lean` is **prefix-free** below a slice's length (`PF`: an encoding followed
by anything is read back, value and rest, from bytes shorter than `2 ^ 63`): the integers' and
booleans' (fixed lengths), the strings' and the lists' (a length, then the elements), and so each
record's, field by field (`peel`). So an input's and an output's bytes determine it
(`inputBytes_inj`, `outputBytes_inj`): what the codec's decoders and `remote.Run.spec`'s `hinj`
need.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote

open github_com.mit_pdos.etcd_grove.examples.etcd.dist.enc
open github_com.mit_pdos.etcd_grove.examples.lib.txnwork
open EtcdGrove EtcdGrove.etcd_txnlin

section pure
variable [GooseExts]

/-- **A prefix-free encoding** below a slice's length (see the file header). -/
def PF {α : Type} (f : α → List w8) : Prop :=
  ∀ a b (r r' : List w8), f a ++ r = f b ++ r' → (f a ++ r).length < 2 ^ 63 → a = b ∧ r = r'

/-- Read one field: its value, the rest, and the rest's bound. -/
theorem peel {α : Type} {f : α → List w8} (hf : PF f) {a b : α} {r r' : List w8}
    (h : f a ++ r = f b ++ r') (hl : (f a ++ r).length < 2 ^ 63) :
    a = b ∧ r = r' ∧ r.length < 2 ^ 63 := by
  obtain ⟨h1, h2⟩ := hf a b r r' h hl
  refine ⟨h1, h2, ?_⟩
  simp only [List.length_append] at hl; omega

theorem pf_u64 : PF encU64 := fun _ _ _ _ h _ => encU64_append_inj h

theorem pf_bool : PF encBool := fun _ _ _ _ h _ => encBool_append_inj h

theorem pf_str : PF encStr := by
  intro s t r r' h hl
  have hl' := congrArg List.length h
  simp only [encStr, List.length_append, encU64_length] at hl hl'
  exact encStr_append_inj h (by omega) (by omega)

theorem w64_len_inj {n m : Nat} (h : W64 n = W64 m) (hn : n < 2 ^ 63) (hm : m < 2 ^ 63) : n = m := by
  have := congrArg (fun w : w64 => w.toNat) h
  simp only [W64, BitVec.toNat_ofInt] at this
  omega

theorem flatMap_aux {α : Type} {f : α → List w8} (hf : PF f) :
    ∀ (l l' : List α) (r r' : List w8), l.length = l'.length →
      l.flatMap f ++ r = l'.flatMap f ++ r' → (l.flatMap f ++ r).length < 2 ^ 63 → l = l' ∧ r = r'
  | [], [], _, _, _, h, _ => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, _, hl, _, _ => by simp at hl
  | a :: l, b :: l', r, r', hl, h, hb => by
    simp only [List.flatMap_cons, List.append_assoc] at h hb
    obtain ⟨rfl, h, hb⟩ := peel hf h hb
    obtain ⟨rfl, rfl⟩ := flatMap_aux hf l l' r r' (by simpa using hl) h hb
    exact ⟨rfl, rfl⟩

theorem length_le_flatMap {α : Type} (f : α → List w8) (hne : ∀ a, 0 < (f a).length) :
    ∀ l : List α, l.length ≤ (l.flatMap f).length
  | [] => by simp
  | a :: l => by
    have := length_le_flatMap f hne l
    have := hne a
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; omega

/-- **A list's encoding** (its length, then its elements'), of elements of non-empty encodings. -/
theorem pf_list {α : Type} {f : α → List w8} (hf : PF f) (hne : ∀ a, 0 < (f a).length) :
    PF (fun l : List α => encU64 (W64 l.length) ++ l.flatMap f) := by
  intro l l' r r' h hl
  simp only [List.append_assoc] at h hl
  obtain ⟨hn, h, hb⟩ := peel pf_u64 h hl
  have h1 := length_le_flatMap f hne l
  have h2 := length_le_flatMap f hne l'
  have hb' := congrArg List.length h
  simp only [List.length_append] at hb hb'
  have hlen := w64_len_inj hn (by omega) (by omega)
  exact flatMap_aux hf l l' r r' hlen h (by simp only [List.length_append]; omega)

/-- Read a list's encoding, written right-associated. -/
theorem peelList {α : Type} {f : α → List w8} (hf : PF f) (hne : ∀ a, 0 < (f a).length)
    {l l' : List α} {r r' : List w8}
    (h : encU64 (W64 l.length) ++ (l.flatMap f ++ r) = encU64 (W64 l'.length) ++ (l'.flatMap f ++ r'))
    (hl : (encU64 (W64 l.length) ++ (l.flatMap f ++ r)).length < 2 ^ 63) :
    l = l' ∧ r = r' ∧ r.length < 2 ^ 63 := by
  rw [← List.append_assoc, ← List.append_assoc] at h
  rw [← List.append_assoc] at hl
  exact peel (f := fun l : List α => encU64 (W64 l.length) ++ l.flatMap f) (pf_list hf hne) h hl

theorem pf_cmp : PF cmpBytes := by
  intro a b r r' h hl
  cases a; cases b
  simp only [cmpBytes, List.append_assoc] at h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_str h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_str h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, rfl, -⟩ := peel pf_str h hl
  exact ⟨rfl, rfl⟩

theorem pf_ropt : PF roptBytes := by
  intro a b r r' h hl
  cases a; cases b
  simp only [roptBytes, List.append_assoc] at h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, rfl, -⟩ := peel pf_bool h hl
  exact ⟨rfl, rfl⟩

theorem pf_tOp : PF tOpBytes := by
  intro a b r r' h hl
  cases a; cases b
  simp only [tOpBytes, List.append_assoc] at h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_str h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_str h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_str h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_ropt h hl
  obtain ⟨rfl, rfl, -⟩ := peel pf_u64 h hl
  exact ⟨rfl, rfl⟩

theorem cmp_ne (c : Cmp) : 0 < (cmpBytes c).length := by
  simp [cmpBytes, encU64_length] <;> omega
theorem tOp_ne (o : TOp) : 0 < (tOpBytes o).length := by
  simp [tOpBytes, encU64_length] <;> omega

theorem pf_cmps : PF cmpsBytes := pf_list pf_cmp cmp_ne
theorem pf_tOps : PF tOpsBytes := pf_list pf_tOp tOp_ne

theorem pf_node : PF nodeBytes := by
  intro a b r r' h hl
  cases a; cases b
  simp only [nodeBytes, List.append_assoc] at h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_cmps h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_tOps h hl
  obtain ⟨rfl, rfl, -⟩ := peel pf_tOps h hl
  exact ⟨rfl, rfl⟩

theorem node_ne (n : NodeM) : 0 < (nodeBytes n).length := by
  simp [nodeBytes, cmpsBytes, encU64_length] <;> omega

theorem pf_vr : PF vrBytes := by
  intro a b r r' h hl
  cases a; cases b
  simp only [vrBytes, List.append_assoc] at h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_str h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, rfl, -⟩ := peel pf_u64 h hl
  exact ⟨rfl, rfl⟩

theorem pf_kv : PF kvBytes := by
  intro a b r r' h hl
  cases a; cases b
  simp only [kvBytes, List.append_assoc] at h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_str h hl
  obtain ⟨rfl, rfl, -⟩ := peel pf_vr h hl
  exact ⟨rfl, rfl⟩

theorem kv_ne (kv : KV) : 0 < (kvBytes kv).length := by
  simp [kvBytes, encStr, encU64_length] <;> omega

theorem pf_kvs : PF kvsBytes := pf_list pf_kv kv_ne

theorem pf_tRes : PF tResBytes := by
  intro a b r r' h hl
  cases a; cases b
  simp only [tResBytes, List.append_assoc] at h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_bool h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_kvs h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, rfl, -⟩ := peel pf_bool h hl
  exact ⟨rfl, rfl⟩

theorem tRes_ne (t : TResM) : 0 < (tResBytes t).length := by
  simp [tResBytes, encU64_length] <;> omega

theorem pf_input : PF inputBytes := by
  intro a b r r' h hl
  cases a; cases b
  simp only [inputBytes, List.append_assoc] at h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_str h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_str h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_str h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_ropt h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_cmps h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_tOps h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_tOps h hl
  obtain ⟨rfl, h, hl⟩ := peelList pf_node node_ne h hl
  obtain ⟨rfl, rfl, -⟩ := peel pf_bool h hl
  exact ⟨rfl, rfl⟩

theorem pf_output : PF outputBytes := by
  intro a b r r' h hl
  cases a; cases b
  simp only [outputBytes, List.append_assoc] at h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_bool h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_bool h hl
  obtain ⟨rfl, h, hl⟩ := peelList pf_tRes tRes_ne h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_kvs h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_u64 h hl
  obtain ⟨rfl, h, hl⟩ := peel pf_bool h hl
  obtain ⟨rfl, rfl, -⟩ := peel pf_kvs h hl
  exact ⟨rfl, rfl⟩

/-- **An input's bytes determine it.** -/
theorem inputBytes_inj {a b : InM} (h : inputBytes a = inputBytes b)
    (hl : (inputBytes a).length < 2 ^ 63) : a = b :=
  (pf_input a b [] [] (by simpa using h) (by simpa using hl)).1

/-- **An output's bytes determine it.** -/
theorem outputBytes_inj {a b : OutM} (h : outputBytes a = outputBytes b)
    (hl : (outputBytes a).length < 2 ^ 63) : a = b :=
  (pf_output a b [] [] (by simpa using h) (by simpa using hl)).1

end pure

end github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote
end Perennial
