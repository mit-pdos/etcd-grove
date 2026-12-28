/-
The proof of `HTTP1` over `bufio.NewReader`, `ReadLine`, `parseRequestLine` and `http.ParseHTTPVersion`: of a client that
sends the preface, the first line is `"PRI * HTTP/2.0"`, or the start of `"PRI * HTTP/2.0\r"` cut by an error (`ReadLine`
does not tell them apart); its version is 2.0, or no version.
-/
module

public import Spec.github_com.soheilhy.cmux.HTTP1
public import Spec.github_com.soheilhy.cmux.parseRequestLine
public import Spec.bufio.NewReaderOk
public import Spec.bufio.Reader__ReadLine
public import Spec.net.http.ParseHTTPVersion
public import Proof.io.LimitedReader
public import Proof.github_com.soheilhy.cmux.DepsInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net github_com.soheilhy

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.soheilhy.cmux.Assumptions]

variable [π : NetProtoGS]

/-- The first `c` splits a list in one way. -/
theorem cmux.split_unique (c : w8) : ∀ (a a' b b' : List w8), a ++ c :: b = a' ++ c :: b' → c ∉ a → c ∉ a' →
    a = a' ∧ b = b'
  | [], [], _, _, h, _, _ => by simpa using h
  | [], x :: a', _, _, h, _, h' => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by rw [h.1]; exact List.mem_cons_self) h'
  | x :: a, [], _, _, h, h', _ => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    exact absurd (by rw [← h.1]; exact List.mem_cons_self) h'
  | x :: a, y :: a', b, b', h, ha, ha' => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := cmux.split_unique c a a' b b' h.2 (fun hm => ha (List.mem_cons_of_mem _ hm))
      (fun hm => ha' (List.mem_cons_of_mem _ hm))
    exact ⟨by rw [h.1, h1], h2⟩

/-- The first line of what a client of a gRPC server sends, or its start, is of the preface's. -/
theorem cmux.preface_line (l t : List w8) (h : cmux.prefaceOk (l ++ t)) (hnl : W8 10 ∉ l) :
    l <+: go!"PRI * HTTP/2.0\r" := by
  have e : cmux.preface = go!"PRI * HTTP/2.0\r" ++ W8 10 :: go!"\r\nSM\r\n\r\n" := rfl
  have hl : l <+: cmux.preface := by
    rcases h with h | h
    · exact (List.prefix_append l t).trans h
    · rcases List.prefix_or_prefix_of_prefix (List.prefix_append l t) h with h' | h'
      · exact h'
      · exact absurd (h'.subset (by rw [e]; simp)) hnl
  rcases List.prefix_or_prefix_of_prefix hl (e ▸ List.prefix_append _ _ : go!"PRI * HTTP/2.0\r" <+: cmux.preface)
    with h' | ⟨s, rfl⟩
  · exact h'
  · rw [e] at hl
    replace hl := (List.prefix_append_right_inj _).1 hl
    cases s with
    | nil => rw [List.append_nil]; exact List.prefix_rfl
    | cons x s =>
      have := (List.cons_prefix_cons.1 hl).1
      exact absurd (by rw [this]; simp) hnl

/-- Its version is not 1. -/
theorem cmux.preface_version (l method uri proto : List w8) (h : l <+: go!"PRI * HTTP/2.0\r")
    (hl : l = method ++ [W8 32] ++ uri ++ [W8 32] ++ proto) (hm : W8 32 ∉ method) (hu : W8 32 ∉ uri) (x y : Nat)
    (hv : http.isVersion proto x y) : x = 2 := by
  obtain ⟨t, ht⟩ := h
  subst hl
  have e : go!"PRI * HTTP/2.0\r" = go!"PRI" ++ W8 32 :: (go!"*" ++ W8 32 :: go!"HTTP/2.0\r") := rfl
  rw [e] at ht
  have ht' : method ++ W8 32 :: (uri ++ W8 32 :: (proto ++ t)) =
      go!"PRI" ++ W8 32 :: (go!"*" ++ W8 32 :: go!"HTTP/2.0\r") := by
    rw [← ht]; simp only [List.append_assoc, List.cons_append, List.nil_append]
  have h1 := cmux.split_unique (W8 32) method _ _ _ ht' hm (by decide)
  have h2 := cmux.split_unique (W8 32) uri _ _ _ h1.2 hu (by decide)
  obtain ⟨hx, -, rfl⟩ := hv
  have h3 : (go!"HTTP/" ++ [W8 (48 + x : Nat), W8 46, W8 (48 + y : Nat)] ++ t)[5]? = (go!"HTTP/2.0\r")[5]? := by rw [h2.2]
  have h4 : W8 (48 + x : Nat) = W8 50 := by simpa using h3
  word

theorem cmux.HTTP1.wp_proof
    (wp_NewReader : bufio.NewReader.specOk (GF := GF) (hG := hG))
    (wp_ReadLine : bufio.Reader.ReadLine.spec (GF := GF) (hG := hG))
    (wp_parse : cmux.parseRequestLine.spec (GF := GF) (hG := hG))
    (wp_version : http.ParseHTTPVersion.spec (GF := GF) (hG := hG)) :
    cmux.HTTP1.spec (GF := GF) (hG := hG) := by
  wp_start as #Hpkg
  wp_auto
  iapply HΦ
  unfold cmux.matcherOk
  iintro !> %r %N %St !> %Ψ ⟨#HR, #HN, #HV, HS⟩ HΨ
  -- the reader's state by the bytes read alone, whether or not it failed or ended: all that `io.Reader`'s contract keeps
  let S : List w8 → IProp GF := fun R => iprop(∃ e, St e R)
  ihave HS : S [] $$ [HS]
  · iexists .live; iexact HS
  wp_auto
  ihave ⟨#Hio, #Hbufio, #Hhttp, -⟩ := cmux.deps_init $$ Hpkg
  ihave HEOF := _root_.Perennial.io.eof_of_init $$ Hio
  iunfold _root_.Perennial.errors.newVar at HEOF
  icases HEOF with ⟨%xe, #Heof, -⟩
  wp_alloc lr as Hlr
  wp_auto
  ihave #Hrd := connReadOk_readerOk r N St $$ [$HR $HN]
  have hN : (W64 4096).toNat = 4096 := rfl
  ihave #Hlim := io.limReaderOkPre (fun _ m => 0 < m) lr r (W64 4096) S (fun _ e => netErrOk e) []
    (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe) (by decide)
    (by intro ii T h _; cases h; exact ⟨xe, rfl⟩) $$ [$Hrd $Heof]
  wp_apply wp_NewReader ⟨go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty, #lr⟩
    (io.limPre (fun _ m => 0 < m) (W64 4096) []) (io.limS lr r (W64 4096) S [])
    (io.limE (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe) (W64 4096)
      (fun _ e => netErrOk e) []) [] $$ [Hlr HS] as %br Hbr
  · iframe Hbufio Hlim
    isplitr
    · ipureintro; intro h; injection h with h; revert h; unfold _root_.Perennial.io.LimitedReader.ty _root_.Perennial.bufio.Reader.ty; simp
    isplitr
    · iapply bufio.preUpTo_of_pure
      intro r' m h0 _ hlt
      rw [hN] at hlt ⊢; omega
    unfold io.limS
    rw [show (W64 4096 - W64 ((([] : List w8).length : Nat) : Int)) = W64 4096 by decide, List.nil_append]
    iframe Hlr HS
    ipureintro; simp
  wp_apply wp_ReadLine $$ Hbr as %line %part %err ⟨%raw, %l, Hl, Hback, Hres⟩
  -- the matcher's answer is `false`: it gives the connection back
  have hout : iprop(bufio.ownBufReader br ⟨go.GoType.PointerType _root_.Perennial.io.LimitedReader.ty, #lr⟩
      (io.limPre (fun _ m => 0 < m) (W64 4096) []) (io.limS lr r (W64 4096) S [])
      (io.limE (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #xe) (W64 4096)
        (fun _ e => netErrOk e) []) ([] ++ raw)) ⊢ ∃ t, S (raw ++ t) := by
    unfold bufio.ownBufReader bufio.ownBufReaderE io.limS
    iintro ⟨-, -, %pend, %perr, ⟨-, HS, -⟩, -⟩
    iexists pend
    rw [List.nil_append, List.nil_append]
    iexact HS
  by_cases hbad : err ≠ interface.nil ∨ part = true
  · -- an error, or a line longer than the buffer
    ihave Hbr := Hback $$ Hl
    ihave ⟨%t, HS⟩ := hout $$ Hbr
    rcases err with ei | _
    · wp_auto
      iapply HΨ
      icases HS with ⟨%st, HS⟩
      iexists st, _
      iframe HS
      ipureintro; simp
    · obtain rfl : part = true := by simpa using hbad
      wp_auto
      iapply HΨ
      icases HS with ⟨%st, HS⟩
      iexists st, _
      iframe HS
      ipureintro; simp
  obtain ⟨rfl, rfl⟩ : err = interface.nil ∧ part = false := by
    exact ⟨Classical.byContradiction fun h => hbad (.inl h), by cases part with | false => rfl | true => exact absurd (.inr rfl) hbad⟩
  ihave %hline : ⌜W8 10 ∉ l ∧ ∃ t, raw = l ++ t⌝ $$ [Hres]
  · icases Hres with (%h | %h | ⟨%h, -⟩) <;> ipureintro
    · refine ⟨h.2.2.1, ?_⟩
      rcases h.2.2.2 with h | h
      · exact ⟨_, h⟩
      · exact ⟨_, h.1⟩
    · exact ⟨h.2.2.1, [], by rw [h.2.1, List.append_nil]⟩
    · exact absurd rfl h.1
  obtain ⟨hnl, t1, rfl⟩ := hline
  wp_auto
  wp_apply wp_bytes_to_string line l _ $$ Hl as Hl
  ihave Hbr := Hback $$ Hl
  ihave ⟨%t2, HS⟩ := hout $$ Hbr
  icases HS with ⟨%st, HS⟩
  ihave ⟨HS, HV2⟩ := HV $$ HS
  wp_apply wp_parse $$ Hpkg as %method %uri %proto %ok %hp
  icases HV2 with %hV
  have hl := cmux.preface_line l (t1 ++ t2) (by rwa [← List.append_assoc]) hnl
  rcases hp with ⟨rfl, hle, hm, hu⟩ | ⟨rfl, -⟩
  rotate_left
  · wp_auto
    iapply HΨ
    iexists st, _
    iframe HS
    ipureintro; simp
  wp_auto
  wp_apply wp_version $$ Hhttp as %major %minor %ok %hv
  rcases hv with ⟨rfl, x, y, hv, rfl, rfl⟩ | ⟨rfl, -⟩
  · obtain rfl := cmux.preface_version l method uri proto hl hle hm hu x y hv
    wp_auto
    iapply HΨ
    iexists st, _
    iframe HS
    ipureintro; simp
  · wp_auto
    iapply HΨ
    iexists st, _
    iframe HS
    ipureintro; simp

end proof

end EtcdGrove
end Perennial
