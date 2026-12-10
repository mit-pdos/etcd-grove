/-
`snap.Snapshotter.DBFilePath`'s lemmas (smallax, 2026-12-10, #92): its `dbFilePath(id)` is
`snapDBPath sd id`.

* `path.joinModel_pairC`/`joinModel_triple_snocC`: `CleanIdem`'s `joinModel_pair`/`joinModel_triple_snoc`
  with the appended element a clean segment (`cleanSeg`: no `/`, not `.` or `..`, may hold `.`), in place of
  a plain one (no `.` at all), which a snapshot's name (`<16 hex>.snap.db`) is not. The proofs are
  `CleanIdem`'s, whose step lemma (`cleanStep_seg`) already takes a clean segment.
* `snap.joinModel_snapDBPath`: `filepath.Join(sd, name)` of the snapshot directory of a data directory
  (`config.snapDirOf dd`, which ends in the element `snap`) and an index's name is `snapDBPath sd i`.
* `snap.wp_Sprintf_snapDBName`: `fmt.Sprintf("%016x.snap.db", id)` is `snapDBName id`, from Perennial's
  `fmt.wp_Sprintf_render` (as `fmt.SprintfWalName`'s proof).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import Proof.fmt.WalName
public import Perennial.Proof.fmt.Results

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

namespace path

/-- `cleanModel_snoc` with `s` a clean segment. -/
theorem cleanModel_snocC (p s : List w8) (hp : p ≠ []) (hs : cleanSeg s) :
    cleanModel (p ++ [slash] ++ s) = appSeg (cleanModel p) s := by
  have h0 : 0 < p.length := List.length_pos_iff.2 hp
  have hsl : 0 < s.length := List.length_pos_iff.2 hs.1
  obtain ⟨dd, hI⟩ := cleanModel_out p hp (decide (p.getD 0 0 = slash))
  have hg : (p ++ [slash] ++ s).getD 0 0 = p.getD 0 0 := by
    rw [List.append_assoc]; exact getD_app_lt h0
  generalize hrt : decide (p.getD 0 0 = slash) = rt at hI
  have hne : p ++ [slash] ++ s ≠ [] := by simp [hp]
  unfold cleanModel
  rw [if_neg hne, if_neg hp]
  simp only
  rw [hg, hrt, cleanLoop_eq_S, cleanLoop_eq_S]
  rw [cleanLoop_eq_S] at hI
  have happ := cleanLoopS_app (p := p) (t := [slash] ++ s) (Or.inr rfl) rt (if rt then 1 else 0)
    (if rt then [slash] else []) (if rt then 1 else 0) (by split <;> omega)
  rw [List.append_assoc, happ]
  generalize cleanLoopS p rt (if rt then 1 else 0) (if rt then [slash] else []) (if rt then 1 else 0) = st at hI ⊢
  obtain ⟨r1, o, d⟩ := st
  simp only at hI ⊢
  have hsl' : (p ++ ([slash] ++ s)).getD p.length 0 = slash := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]; simp
  rw [cleanLoopS_step _ _ _ _ _ (by simp), cleanStep_slash _ _ _ _ _ hsl']
  simp only
  rw [show p ++ ([slash] ++ s) = (p ++ [slash]) ++ s ++ [] by simp,
    show p.length + 1 = (p ++ [slash]).length by simp]
  rw [cleanLoopS_step _ _ _ _ _ (by simp; omega), cleanStep_seg _ s [] o rt d hs (Or.inl rfl),
    cleanLoopS_stop _ _ _ _ _ (by simp; omega)]
  simp only
  rw [if_neg (by simp [hs.1])]
  exact sep_appSeg hI s

/-- `joinModel_pair` with `s` a clean segment. -/
theorem joinModel_pairC (x s : List w8) (hs : cleanSeg s) :
    joinModel [x, s] = appSeg (cleanModel x) s := by
  have hsl : 0 < s.length := List.length_pos_iff.2 hs.1
  unfold joinModel
  rw [if_neg (by simp [hs.1])]
  by_cases hx : x = []
  · subst hx
    have hb : joinBuf [[], s] [] = s := by simp [joinBuf, hs.1]
    rw [hb]
    have hcs : cleanModel s = s :=
      cleanModel_of_CInv (rt := false) (dd := 0)
        ⟨0, [s], by simpa using hs, nofun, by simp [rend_single], by simp [rend_nil]⟩ hs.1
    rw [hcs]
    unfold appSeg cleanModel; simp [lit_dot]
  · have hxl : 0 < x.length := List.length_pos_iff.2 hx
    have : joinBuf [x, s] [] = x ++ [slash] ++ s := by simp [joinBuf, hx, hxl]
    rw [this, cleanModel_snocC x s hx hs]

/-- `joinModel_triple_snoc` with `c` a clean segment: `Join(Join(d, a, b), c) = Join(d, a, b) + "/" + c`. -/
theorem joinModel_triple_snocC (d a b c : List w8) (ha : plainSeg a) (hb : plainSeg b)
    (hc : cleanSeg c) (hb2 : 2 ≤ b.length) :
    joinModel [joinModel [d, a, b], c] = joinModel [d, a, b] ++ [slash] ++ c := by
  rw [joinModel_pairC _ c hc, cleanModel_joinModel _ (by simp [ha.1])]
  have hl : b.length ≤ (joinModel [d, a, b]).length := by
    rw [← joinModel_triple d a b ha hb, joinModel_pair _ b hb]; exact appSeg_length_ge _ _
  unfold appSeg
  rw [if_neg (by intro h; rw [h] at hl; simp at hl; omega),
    if_neg (by intro h; rw [h] at hl; simp at hl; omega)]

end path

namespace snap

/-- A snapshot's name is a clean segment (`NameOk`'s facts). -/
theorem snapDBName_cleanSeg (i : w64) : path.cleanSeg (snapDBName i) := by
  obtain ⟨h1, h2, h3, h4, -⟩ := snapDBName_nameOk i
  exact ⟨h1, fun c hc e => h4 (by subst e; exact hc), h2, h3⟩

/-- **`filepath.Join(sd, name)` of the snapshot directory and an index's name is `snapDBPath sd i`**
(`db.go:121-123`, `dbFilePath`): `sd = config.snapDirOf dd` ends in the element `snap`, so the join appends. -/
theorem joinModel_snapDBPath [GooseExts] (dd : GoString) (i : w64) :
    path.joinModel [config.snapDirOf dd, snapDBName i] = snapDBPath (config.snapDirOf dd) i := by
  unfold config.snapDirOf snapDBPath
  rw [path.joinModel_triple_snocC dd go!"member" go!"snap" (snapDBName i) (by decide) (by decide)
    (snapDBName_cleanSeg i) (by decide)]
  simp only [List.append_assoc, List.singleton_append]
  rfl

/-- The digits of `WalFs.hex16` as `fmt.hexPad`'s (`OpenNames.lean`'s `hexDigits_hexPad`, without the WAL's
model). -/
theorem hexDigits_hexPad (w n : Nat) :
    ((List.range w).reverse).map (fun i => WalFs.hexDigit (n / 16 ^ i % 16)) = fmt.hexPad w n := by
  have hdig : ∀ y, y < 16 → WalFs.hexDigit y = _root_.Perennial.fmt.hexDigitByte y := by decide
  induction w generalizing n with
  | zero => rfl
  | succ w ih =>
    rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, ← List.map_reverse, List.map_map]
    simp only [fmt.hexPad, List.map_cons, List.map_nil]
    rw [← ih (n / 16)]
    congr 1
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    · simp only [Nat.pow_zero, Nat.div_one]
      rw [hdig _ (Nat.mod_lt _ (by decide))]

/-- The pieces of `%016x.snap.db`. -/
theorem encode_snapDBName :
    go!"%016x.snap.db" =
      _root_.Perennial.fmt.encode [.dir (some 16) _root_.Perennial.fmt.verb_x, .lit go!".snap.db"] := by
  simp [_root_.Perennial.fmt.encode, _root_.Perennial.fmt.Piece.encode, _root_.Perennial.fmt.decimalNat_eq,
    _root_.Perennial.fmt.digitByte, _root_.Perennial.fmt.verb_x]

open Iris Iris.BI Iris.ProofMode in
/-- **`fmt.Sprintf("%016x.snap.db", id)`** of a `uint64` is `snapDBName id` (`db.go:122`). -/
theorem wp_Sprintf_snapDBName [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
    {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [go.Semantics]
    [_root_.Perennial.fmt.Assumptions] (id : w64) (sl : GoSlice) (dq : DFrac) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.fmt ∗ sl ↦*{dq} [interface.mkOk go.uint64 #id] }}
      (App (App (Val (@! _root_.Perennial.fmt.Sprintf)) (Val #(go!"%016x.snap.db"))) (Val #sl))
    {{ (r : GoString), RET #r; sl ↦*{dq} [interface.mkOk go.uint64 #id] ∗ ⌜r = snapDBName id⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hsl⟩ HΦ
  iapply (_root_.Perennial.fmt.wp_Sprintf_render _ _ sl _ [.int (uint.Z id)] dq
    encode_snapDBName ?fits ?nm ?nq) $$ [Hsl]
  case fits =>
    exact .dir _ _ _ _ _ ⟨by simp, by simp [_root_.Perennial.fmt.ZeroWidthOk]⟩ (.lit _ _ _ (by decide) .nil)
  case nm => simp [_root_.Perennial.fmt.Arg.NoMethod]
  case nq => intro zw h; simp [_root_.Perennial.fmt.verb_x, _root_.Perennial.fmt.verb_q] at h
  · iframe
    isplitr
    · iexact Hpkg
    iapply BigSepL2.bigSepL2_cons.2
    isplitr
    · simp only [_root_.Perennial.fmt.isArg]; ipureintro; exact .uint64 id
    iapply BigSepL2.bigSepL2_nil.2
    itrivial
  inext
  iintro %r ⟨Hsl, -, %Hr⟩
  iapply HΦ
  iframe
  ipureintro
  rw [Hr]
  simp only [_root_.Perennial.fmt.render, _root_.Perennial.fmt.dirOutFn, if_pos rfl, Option.getD_some,
    List.append_nil]
  rw [fmt.hexPad16_uint, snapDBName, WalFs.hex16, hexDigits_hexPad, if_pos trivial]

end snap

end EtcdGrove
end Perennial
