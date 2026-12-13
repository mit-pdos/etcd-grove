/-
**Lemmas of the mux vocabulary** (#85, for `etcdhttp.newPeerHandler`): a handler of an address is a
handler of whatever a mux routes to it (`handlerFor_of_handlerOk`), a handler's lent resource can
carry a frame (`handlerOk_frame`), and a function registered by `HandleFunc` (`HandlerFunc(f)`) is a
handler of its pattern when calling `f` directly is (`handlerFor_HandlerFunc`: its `ServeHTTP` is the
translated `f(w, r)`). No trusted text: proved from the definitions of `Boundary.lean` and net/http's
translation.
-/
module

public import Proof.net.http.Boundary

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI Iris.ProofMode

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- A handler of `a` is a handler of `a` for whatever a mux routes to it. -/
theorem handlerFor_of_handlerOk (H : HttpNet GF) (a : GoString) (Rs : IProp GF)
    (pats : List GoString) (pat : GoString) (h : GoInterface) :
    handlerOk H a Rs h ⊢ handlerFor H a Rs pats pat h := by
  unfold handlerOk handlerFor
  iintro ⟨%hi, %Hh, #Hs⟩
  iexists hi
  isplitr
  · ipureintro; exact Hh
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  iapply Hs $$ Hra %Hr.1 Hreq Htk Hbody Hw Hhd %Hfl HRs

/-- **A handler's lent resource with a frame**: a handler lending `Rs` lends `Rs ∗ X`, passing `X`
through untouched. -/
theorem handlerOk_frame (H : HttpNet GF) (a : GoString) (Rs X : IProp GF) (h : GoInterface) :
    handlerOk H a Rs h ⊢ handlerOk H a iprop(Rs ∗ X) h := by
  unfold handlerOk
  iintro ⟨%hi, %Hh, #Hs⟩
  iexists hi
  isplitr
  · ipureintro; exact Hh
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl ⟨HRs, HX⟩
  iapply wp_wand $$ [Hra Htk Hbody Hw Hhd HRs]
  · iapply Hs $$ Hra %Hr Hreq Htk Hbody Hw Hhd %Hfl HRs
  iintro %v ⟨HRs, Hd⟩
  iframe

/-- The same, for the requests routed to `pat`. -/
theorem handlerFor_frame (H : HttpNet GF) (a : GoString) (Rs X : IProp GF)
    (pats : List GoString) (pat : GoString) (h : GoInterface) :
    handlerFor H a Rs pats pat h ⊢ handlerFor H a iprop(Rs ∗ X) pats pat h := by
  unfold handlerFor
  iintro ⟨%hi, %Hh, #Hs⟩
  iexists hi
  isplitr
  · ipureintro; exact Hh
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl ⟨HRs, HX⟩
  iapply wp_wand $$ [Hra Htk Hbody Hw Hhd HRs]
  · iapply Hs $$ Hra %Hr Hreq Htk Hbody Hw Hhd %Hfl HRs
  iintro %v ⟨HRs, Hd⟩
  iframe

/-- **A function handling what is routed to `pat`** (persistent): `handlerFor`'s contract, of the
call `f(w, r)` itself. -/
def handlerFnFor (H : HttpNet GF) (a : GoString) (Rs : IProp GF) (pats : List GoString)
    (pat : GoString) (f : GoFunc) : IProp GF :=
  iprop(□ (∀ (wi : GoInterfaceOk) (r : Loc) (R : HReq) (γk : GName) (rd : GoInterface),
      reqAt r R rd -∗ ⌜R.host = a ∧ muxRoute pats R = some pat⌝ -∗ □ (H.proto a).req R γk -∗
        reqTicketOnce R γk -∗ reqBody H a R γk rd -∗ respWriter H (GoInterface.ok wi) a R γk none [] -∗
        respHdrs (GoInterface.ok wi) [] -∗
        ⌜go.typeSetContains wi.ty _root_.Perennial.net.http.Flusher.ty = true⌝ -∗ Rs -∗
        WP (App (App (Val #f) (Val #(GoInterface.ok wi))) (Val #r))
          {{ v, Rs ∗ handlerDone H (GoInterface.ok wi) a R γk v }}))

instance handlerFnFor_persistent (H : HttpNet GF) (a : GoString) (Rs : IProp GF)
    (pats : List GoString) (pat : GoString) (f : GoFunc) :
    Persistent (handlerFnFor H a Rs pats pat f) := by
  unfold handlerFnFor; infer_instance

instance handlerFor_persistent (H : HttpNet GF) (a : GoString) (Rs : IProp GF)
    (pats : List GoString) (pat : GoString) (h : GoInterface) :
    Persistent (handlerFor H a Rs pats pat h) := by
  unfold handlerFor; infer_instance

/-- (#90 R2) **A handler for what one mux routes to `pat₀` handles what another routes to `pat`**, when every
request the second routes to `pat` the first routes to `pat₀` (`handlerFor` asks only the route). -/
theorem handlerFor_mono (H : HttpNet GF) (a : GoString) (Rs : IProp GF) (pats₀ pats : List GoString)
    (pat₀ pat : GoString) (h : GoInterface)
    (hr : ∀ R : HReq, muxRoute pats R = some pat → muxRoute pats₀ R = some pat₀) :
    handlerFor H a Rs pats₀ pat₀ h ⊢ handlerFor H a Rs pats pat h := by
  unfold handlerFor
  iintro ⟨%hi, %Hh, #Hs⟩
  iexists hi
  isplitr
  · ipureintro; exact Hh
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  iapply Hs $$ Hra %(And.intro Hr.1 (hr R Hr.2)) Hreq Htk Hbody Hw Hhd %Hfl HRs

end lemmas

/-! ### `route` picks the longest matching pattern (#90 R2) -/

section routing
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]


/-- `route`'s step. -/
def routeStep (best : Option GoString) (p : GoString) : Option GoString :=
  match best with
  | none => some p
  | some b => if b.length < p.length then some p else some b

theorem routeStep_none (p : GoString) : routeStep none p = some p := rfl

theorem routeStep_some (b p : GoString) :
    routeStep (some b) p = if b.length < p.length then some p else some b := rfl

theorem route_eq_fold (pats : List GoString) (path : GoString) :
    route pats path = (pats.filter (fun p => patMatches p path)).foldl routeStep none := rfl

theorem routeStep_fold_longest (l : List GoString) (acc : Option GoString) (r : GoString)
    (h : l.foldl routeStep acc = some r) :
    (∀ c, acc = some c → c.length ≤ r.length) ∧ (∀ q ∈ l, q.length ≤ r.length) := by
  induction l generalizing acc with
  | nil =>
    refine ⟨fun c hc => ?_, fun q hq => by cases hq⟩
    subst hc
    simp only [List.foldl_nil, Option.some.injEq] at h
    subst h
    exact Nat.le_refl _
  | cons q l ih =>
    rw [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih _ h
    have hq : q.length ≤ r.length := by
      cases acc with
      | none => exact h1 q rfl
      | some c =>
        by_cases hlt : c.length < q.length
        · exact h1 q (by rw [routeStep_some, if_pos hlt])
        · have := h1 c (by rw [routeStep_some, if_neg hlt]); omega
    refine ⟨fun c hc => ?_, fun q' hq' => ?_⟩
    · subst hc
      by_cases hlt : c.length < q.length
      · omega
      · exact h1 c (by rw [routeStep_some, if_neg hlt])
    · rcases List.mem_cons.1 hq' with rfl | hq'
      · exact hq
      · exact h2 q' hq'

theorem routeStep_fold_some (l : List GoString) (c : GoString) :
    ∃ r, l.foldl routeStep (some c) = some r := by
  induction l generalizing c with
  | nil => exact ⟨c, rfl⟩
  | cons q l ih =>
    rw [List.foldl_cons, routeStep_some]
    by_cases hlt : c.length < q.length
    · rw [if_pos hlt]; exact ih q
    · rw [if_neg hlt]; exact ih c

theorem routeStep_fold_mem (l : List GoString) (acc : Option GoString) (r : GoString)
    (h : l.foldl routeStep acc = some r) : acc = some r ∨ r ∈ l := by
  induction l generalizing acc with
  | nil => exact Or.inl h
  | cons q l ih =>
    rw [List.foldl_cons] at h
    rcases ih _ h with h1 | h1
    · cases acc with
      | none =>
        rw [routeStep_none] at h1
        cases h1
        exact Or.inr (List.mem_cons_self ..)
      | some c =>
        rw [routeStep_some] at h1
        by_cases hlt : c.length < q.length
        · rw [if_pos hlt] at h1
          cases h1
          exact Or.inr (List.mem_cons_self ..)
        · rw [if_neg hlt] at h1
          exact Or.inl h1
    · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- The pattern a path is routed to matches it. -/
theorem route_matches' {pats : List GoString} {path r : GoString} (h : route pats path = some r) :
    patMatches r path = true := by
  rw [route_eq_fold] at h
  rcases routeStep_fold_mem _ none r h with h1 | h1
  · cases h1
  · exact (List.mem_filter.1 h1).2

/-- (#90 R2) **A path starting `/r` that a mux routes, the mux of `/` and `/leases` routes to `/`**: not
`/leases`, not redirected (no `p ++ "/"` is `/` or `/leases`), clean as the first mux found it. -/
theorem muxRoute_root_of_r (pats : List GoString) (R : HReq) (pat t : GoString)
    (hp : R.path = go!"/r" ++ t) (h : muxRoute pats R = some pat) :
    muxRoute [go!"/", go!"/leases"] R = some go!"/" := by
  have hc : (R.meth != go!"CONNECT" && !cleanPath R.path) = false := by
    unfold muxRoute at h
    cases hb : (R.meth != go!"CONNECT" && !cleanPath R.path)
    · rfl
    · rw [hb, Bool.or_true] at h
      simp at h
  have hs : slashRedir [go!"/", go!"/leases"] R.path = false := by
    have hx : [go!"/", go!"/leases"].contains (R.path ++ [W8 47]) = false := by
      rw [hp]; first | rfl | simp
    unfold slashRedir
    rw [hx, Bool.and_false]
  have h1 : patMatches go!"/" R.path = true := by
    rw [hp]; first | rfl | simp [patMatches]
  have h2 : patMatches go!"/leases" R.path = false := by
    rw [hp]; first | rfl | simp [patMatches]
  unfold muxRoute
  rw [hs, hc, Bool.false_or]
  simp [route, List.filter_cons, h1, h2]

/-- A request a mux routes to `/raft` the mux of `/` and `/leases` routes to `/` (#90 R2). -/
theorem muxRoute_root_of_raft (pats : List GoString) (R : HReq)
    (h : muxRoute pats R = some go!"/raft") :
    muxRoute [go!"/", go!"/leases"] R = some go!"/" := by
  have hm := route_matches' (route_of_muxRoute h)
  unfold patMatches at hm
  rw [if_neg (by decide)] at hm
  have hp : R.path = go!"/raft" := (beq_iff_eq.1 hm).symm
  exact muxRoute_root_of_r pats R _ go!"aft"
    (by rw [hp]; all_goals first | rfl | simp only [List.cons_append, List.nil_append]) h

/-- A request a mux routes to `/raft/` the mux of `/` and `/leases` routes to `/` (#90 R2). -/
theorem muxRoute_root_of_raftSl (pats : List GoString) (R : HReq)
    (h : muxRoute pats R = some (go!"/raft" ++ go!"/")) :
    muxRoute [go!"/", go!"/leases"] R = some go!"/" := by
  have hm := route_matches' (route_of_muxRoute h)
  unfold patMatches at hm
  rw [if_pos (by decide)] at hm
  obtain ⟨u, hu⟩ := List.isPrefixOf_iff_prefix.1 hm
  exact muxRoute_root_of_r pats R _ (go!"aft/" ++ u)
    (by rw [← hu]; simp only [List.cons_append, List.nil_append, List.append_assoc]) h

/-- A path some registered pattern matches is routed somewhere. -/
theorem route_ne_none {pats : List GoString} {path p : GoString} (hp : p ∈ pats)
    (hm : patMatches p path = true) : route pats path ≠ none := by
  rw [route_eq_fold]
  have hmem : p ∈ pats.filter (fun q => patMatches q path) := List.mem_filter.2 ⟨hp, hm⟩
  generalize pats.filter (fun q => patMatches q path) = l at hmem ⊢
  cases l with
  | nil => cases hmem
  | cons q l =>
    obtain ⟨r, hr⟩ := routeStep_fold_some l q
    rw [List.foldl_cons, routeStep_none, hr]
    exact Option.some_ne_none r

/-- The pattern a path is routed to is at least as long as every registered pattern matching it. -/
theorem route_longest {pats : List GoString} {path r p : GoString} (h : route pats path = some r)
    (hp : p ∈ pats) (hm : patMatches p path = true) : p.length ≤ r.length := by
  rw [route_eq_fold] at h
  exact (routeStep_fold_longest _ none r h).2 p (List.mem_filter.2 ⟨hp, hm⟩)

/-- A mux with `/leases` registered routes `/leases` (to `/leases`): its own `404`/`307` is never at it. -/
theorem muxRoute_leases_ne_none {pats : List GoString} {R : HReq} (hp : go!"/leases" ∈ pats)
    (hR : R.path = go!"/leases") : muxRoute pats R ≠ none := by
  have hcont : pats.contains go!"/leases" = true := by simpa using hp
  have hs : slashRedir pats go!"/leases" = false := by
    unfold slashRedir
    rw [hcont]
    simp only [Bool.not_true, Bool.and_false, Bool.false_and]
  have hc : cleanPath go!"/leases" = true := by
    first
      | (simp [cleanPath, cleanSegs, List.splitOn, List.splitOnP, List.splitOnP.go]; done)
      | (unfold cleanPath; simp [List.splitOn, List.splitOnP, List.splitOnP.go, cleanSegs]; done)
      | (simp (config := {decide := true}) [cleanPath, cleanSegs, List.splitOn, List.splitOnP, List.splitOnP.go])
      | decide +kernel
  have hcond : (slashRedir pats R.path || (R.meth != go!"CONNECT" && !cleanPath R.path)) = false := by
    rw [hR, hs, hc]
    simp
  unfold muxRoute
  simp only [hcond, Bool.false_eq_true, ↓reduceIte]
  rw [hR]
  exact route_ne_none hp (by first | decide | decide +kernel)

/-- A mux with `/leases` registered routes no request to `/leases` to `/`. -/
theorem muxRoute_root_ne_leases {pats : List GoString} {R : HReq} (hp : go!"/leases" ∈ pats)
    (h : muxRoute pats R = some go!"/") : R.path ≠ go!"/leases" := by
  intro hR
  have hl := route_longest (route_of_muxRoute h) hp (by rw [hR]; decide)
  revert hl
  decide

end routing

section dispatch
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]

/-- **`HandlerFunc(f)` dispatches to `f`**: what `HandleFunc(pat, f)` registers handles what is routed
to `pat` when `f` does (`HandlerFunc.ServeHTTP`, translated: `f(w, r)`). -/
theorem handlerFor_HandlerFunc (H : HttpNet GF) (a : GoString) (Rs : IProp GF)
    (pats : List GoString) (pat : GoString) (f : GoFunc) :
    handlerFnFor H a Rs pats pat f ⊢
      handlerFor H a Rs pats pat
        (interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f) := by
  unfold handlerFnFor handlerFor
  iintro #Hf
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %wi %r %R %γk %rd Hra %Hr #Hreq Htk Hbody Hw Hhd %Hfl HRs
  wp_method_call
  wp_auto
  wp_bind (App (App (Val _) (Val _)) (Val _))
  iapply wp_wand $$ [Hra Htk Hbody Hw Hhd HRs]
  · iapply Hf $$ Hra %Hr Hreq Htk Hbody Hw Hhd %Hfl HRs
  iintro %v ⟨HRs, Hd⟩
  cases hp : v.isPanic
  · wp_auto
    iframe HRs
    unfold handlerDone
    icases Hd with (Hd | ⟨%hp', -⟩)
    · ileft; iexact Hd
    · rw [hp] at hp'; cases hp'
  · obtain ⟨p, rfl⟩ := val.isPanic_eq_true hp
    wp_auto
    iframe

end dispatch

end http
end EtcdGrove
end Perennial
