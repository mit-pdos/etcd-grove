/-
**DRAFT (#85, not linked)**: the proof of `etcdhttp.newPeerHandler.spec` (`peer.go:48-82`): the two handler
constructors run as translated (their structs, read-only, are what `membersRouteOk`/`promoteRouteOk` quantify
over), a `ServeMux` with ten registrations of distinct literal patterns (three of them only for a non-`nil`
handler), and the mux's dispatch (`mux_handlerOk_spec`) over each route's obligation. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.newPeerHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Cluster
public import Spec.net.http.NotFound
public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.net.http.Assumptions]
variable [eh_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `handlerOk` is persistent (as `restart/Defs.lean`'s local instance). -/
local instance handlerOk_persistent' (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (h : GoInterface) :
    Persistent (http.handlerOk H a Rs h) := by
  unfold http.handlerOk; infer_instance

/-- **The peer mux being built** (local to this proof): its registrations so far, at patterns of `S` (and at
`/leases` once `S` has it: #90 R2), each a handler of what the mux routes to its pattern, under any pattern list
with `/leases` (the `/` route answers `404` only to what `/leases` does not take). -/
def etcdhttp.nphMuxInv (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (m : Loc) (S : List GoString) :
    IProp GF :=
  iprop(∃ regs : List (GoString × GoInterface), http.muxOwn m regs ∗ ⌜∀ p ∈ regs.map Prod.fst, p ∈ S⌝ ∗
    ⌜go!"/leases" ∈ S → go!"/leases" ∈ regs.map Prod.fst⌝ ∗
    □ ∀ reg : GoString × GoInterface, ⌜reg ∈ regs⌝ → ∀ pats : List GoString, ⌜go!"/leases" ∈ pats⌝ →
      http.handlerFor H a Rs pats reg.1 reg.2)

theorem etcdhttp.nphMuxInv_init (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (m : Loc) :
    http.muxOwn m [] ⊢ etcdhttp.nphMuxInv H a Rs m [] := by
  unfold etcdhttp.nphMuxInv
  iintro Hm
  iexists []
  iframe Hm
  isplitr
  · ipureintro; intro p hp; cases hp
  isplitr
  · ipureintro; intro h; cases h
  iintro !> %reg %hr
  cases hr

theorem etcdhttp.nphMuxInv_mono (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (m : Loc)
    (S S' : List GoString) (hS : ∀ p ∈ S, p ∈ S') (hL : go!"/leases" ∈ S' → go!"/leases" ∈ S) :
    etcdhttp.nphMuxInv H a Rs m S ⊢ etcdhttp.nphMuxInv H a Rs m S' := by
  unfold etcdhttp.nphMuxInv
  iintro ⟨%regs, Hm, %hr, %hl, #Hr⟩
  iexists regs
  iframe Hm Hr
  isplitr
  · ipureintro; exact fun p hp => hS p (hr p hp)
  · ipureintro; exact fun h => hl (hL h)

/-- A pattern not registered, other than `/leases`, added to the bound. -/
theorem etcdhttp.nphMuxInv_mono_cons (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (m : Loc)
    (S : List GoString) (q : GoString) (hq : go!"/leases" ≠ q) :
    etcdhttp.nphMuxInv H a Rs m S ⊢ etcdhttp.nphMuxInv H a Rs m (q :: S) :=
  etcdhttp.nphMuxInv_mono H a Rs m S (q :: S) (fun p hp => List.mem_cons_of_mem _ hp)
    (fun h => (List.mem_cons.1 h).resolve_left hq)

/-- One `Handle(pat, h)` on the mux being built. -/
theorem etcdhttp.nphMuxInv_handle (hHdl : http.Handle_spec (GF := GF)) (H : http.HttpNet GF) (a : GoString)
    (Rs : IProp GF) (m : Loc) (S : List GoString) (pat : GoString) (h : GoInterface)
    (hlit : http.litPathPat pat) (hreg : http.handlerRegOk h) (hnot : pat ∉ S) (Φ : val → IProp GF) :
    etcdhttp.nphMuxInv H a Rs m S ∗ (□ ∀ pats : List GoString, http.handlerFor H a Rs pats pat h) ∗
      ▷ (etcdhttp.nphMuxInv H a Rs m (pat :: S) -∗ Φ #()) ⊢
    WP (App (App (Val (m @!! go.GoType.PointerType _root_.Perennial.net.http.ServeMux.ty @!!
          go!"Handle")) (Val #pat)) (Val #h)) {{ Φ }} := by
  unfold etcdhttp.nphMuxInv
  iintro ⟨⟨%regs, Hm, %hr, %hl, #Hr⟩, #Hn, HΦ⟩
  iapply (hHdl m regs pat h) $$ [Hm] [HΦ]
  · iframe Hm
    ipureintro
    exact ⟨hlit, hreg, fun hm => hnot (hr pat hm)⟩
  iintro !> Hm
  iapply HΦ
  iexists (regs ++ [(pat, h)])
  iframe Hm
  isplitr
  · ipureintro
    intro p hp
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · exact List.mem_cons_of_mem _ (hr p hp)
    · subst hp; exact List.mem_cons_self
  isplitr
  · ipureintro
    intro hL
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
    rcases List.mem_cons.1 hL with hL | hL
    · exact Or.inr hL
    · exact Or.inl (hl hL)
  iintro !> %reg %hreg' %pats %hLp
  rcases List.mem_append.1 hreg' with hm | hm
  · iapply Hr $$ %reg %hm %pats %hLp
  · rw [List.mem_singleton] at hm
    subst hm
    iapply Hn

/-- One `HandleFunc(pat, f)` on the mux being built. -/
theorem etcdhttp.nphMuxInv_handleFunc (hHF : http.HandleFunc_spec (GF := GF))
    (hgo : net.http.godebugHttpmuxgo121 ≠ go!"1") (H : http.HttpNet GF) (a : GoString)
    (Rs : IProp GF) (m : Loc) (S : List GoString) (pat : GoString) (f : GoFunc)
    (hlit : http.litPathPat pat) (hf : f ≠ func.nil) (hnot : pat ∉ S) (Φ : val → IProp GF) :
    etcdhttp.nphMuxInv H a Rs m S ∗
      (□ ∀ pats : List GoString, ⌜go!"/leases" ∈ pats⌝ → http.handlerFnFor H a Rs pats pat f) ∗
      ▷ (etcdhttp.nphMuxInv H a Rs m (pat :: S) -∗ Φ #()) ⊢
    WP (App (App (Val (m @!! go.GoType.PointerType _root_.Perennial.net.http.ServeMux.ty @!!
          go!"HandleFunc")) (Val #pat)) (Val #f)) {{ Φ }} := by
  unfold etcdhttp.nphMuxInv
  iintro ⟨⟨%regs, Hm, %hr, %hl, #Hr⟩, #Hn, HΦ⟩
  iapply (hHF hgo m regs pat f) $$ [Hm] [HΦ]
  · iframe Hm
    ipureintro
    exact ⟨hlit, hf, fun hm => hnot (hr pat hm)⟩
  iintro !> Hm
  iapply HΦ
  iexists (regs ++ [(pat, interface.mkOk _root_.Perennial.net.http.HandlerFunc.ty #f)])
  iframe Hm
  isplitr
  · ipureintro
    intro p hp
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hp
    rcases hp with hp | hp
    · exact List.mem_cons_of_mem _ (hr p hp)
    · subst hp; exact List.mem_cons_self
  isplitr
  · ipureintro
    intro hL
    simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
    rcases List.mem_cons.1 hL with hL | hL
    · exact Or.inr hL
    · exact Or.inl (hl hL)
  iintro !> %reg %hreg' %pats %hLp
  rcases List.mem_append.1 hreg' with hm | hm
  · iapply Hr $$ %reg %hm %pats %hLp
  · rw [List.mem_singleton] at hm
    subst hm
    iapply http.handlerFor_HandlerFunc
    iapply Hn $$ %pats %hLp

/-- The registrations, as `mux_handlerOk_spec` takes them. -/
theorem etcdhttp.nph_regs_bigSep (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF)
    (regs : List (GoString × GoInterface)) (pats : List GoString) (hL : go!"/leases" ∈ pats) :
    (□ ∀ reg : GoString × GoInterface, ⌜reg ∈ regs⌝ → ∀ pats : List GoString, ⌜go!"/leases" ∈ pats⌝ →
      http.handlerFor H a Rs pats reg.1 reg.2) ⊢
    [∗list] reg ∈ regs, http.handlerFor H a Rs pats reg.1 reg.2 := by
  refine BigSepL.bigSepL_intro (fun k x hk => ?_)
  iintro #Hr
  iapply Hr $$ %x %(List.mem_of_getElem? hk) %pats %hL

/-- **The built mux is a handler of `a`**: `mux_handlerOk_spec` over the registrations, with the mux's own
answers admitted by `peerMuxAnsOk`. -/
theorem etcdhttp.nphMuxInv_handlerOk (H : http.HttpNet GF) (hMux : http.mux_handlerOk_spec H)
    (hgo : net.http.godebugHttpmuxgo121 ≠ go!"1") (a : GoString) (Rs : IProp GF)
    (hAns : etcdhttp.peerMuxAnsOk (H.proto a)) (m : Loc) (S : List GoString) (hS : go!"/leases" ∈ S) :
    etcdhttp.nphMuxInv H a Rs m S ⊢
      http.handlerOk H a Rs (interface.mkOk (go.GoType.PointerType
        _root_.Perennial.net.http.ServeMux.ty) #m) := by
  unfold etcdhttp.nphMuxInv
  iintro ⟨%regs, Hm, -, %hl, #Hr⟩
  iapply (hMux hgo m regs a Rs) $$ Hm
  · iapply (etcdhttp.nph_regs_bigSep H a Rs regs (regs.map Prod.fst) (hl hS))
    iexact Hr
  · iintro !> %R %γk %w %Hnone -
    isplitr
    · iintro %hw
      subst hw
      iapply (hAns.1 R γk (fun hp => http.muxRoute_leases_ne_none (hl hS) hp Hnone))
    · iintro %hw
      iapply (hAns.2.1 R γk w hw)
  · ipureintro
    intro R loc _
    exact ⟨hAns.2.2.1 R, hAns.2.2.2 R loc⟩

/-- The first pattern of a handler argument's list. -/
theorem etcdhttp.nph_route_head (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (q : GoString)
    (ps : List GoString) (h : GoInterface) :
    (□ ∀ pats : List GoString, [∗list] p ∈ q :: ps, http.handlerFor H a Rs pats p h) ⊢
      (□ ∀ pats : List GoString, http.handlerFor H a Rs pats q h) ∗
      (□ ∀ pats : List GoString, [∗list] p ∈ ps, http.handlerFor H a Rs pats p h) := by
  iintro #Hl
  isplitr
  · iintro !> %pats
    ihave Hx := Hl $$ %pats
    ihave ⟨H1, -⟩ := (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hx
    iexact H1
  · iintro !> %pats
    ihave Hx := Hl $$ %pats
    ihave ⟨-, H2⟩ := (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hx
    iexact H2

/-- (#90 R2) The raft route's `/raft` registration. -/
theorem etcdhttp.raftRouteOk_raft (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (h : GoInterface)
    (pats : List GoString) :
    etcdhttp.raftRouteOk H a Rs h ⊢ http.handlerFor H a Rs pats go!"/raft" h := by
  unfold etcdhttp.raftRouteOk
  iintro #Hr
  ihave Hx := Hr $$ %pats
  icases Hx with ⟨H1, -⟩
  iexact H1

/-- (#90 R2) The raft route's `/raft/` registration. -/
theorem etcdhttp.raftRouteOk_raftSl (H : http.HttpNet GF) (a : GoString) (Rs : IProp GF) (h : GoInterface)
    (pats : List GoString) :
    etcdhttp.raftRouteOk H a Rs h ⊢ http.handlerFor H a Rs pats (go!"/raft" ++ go!"/") h := by
  unfold etcdhttp.raftRouteOk
  iintro #Hr
  ihave Hx := Hr $$ %pats
  icases Hx with ⟨-, H2⟩
  iexact H2

/-- `http.NotFound` is not a nil function. -/
theorem etcdhttp.nph_notFound_ne_nil : functions _root_.Perennial.net.http.NotFound [] ≠ func.nil := by
  intro h
  have hu := FuncUnfold.func_unfold (f := _root_.Perennial.net.http.NotFound) (type_args := [])
  rw [h, go.intoVal_unfold GoFunc] at hu
  simp [func.nil, _root_.Perennial.net.http.NotFound.impl] at hu

/-- **The `/` route**: `http.NotFound` answers what is routed to `/` with Go's `404`, which `peerMuxAnsOk`
admits, with no header. -/
theorem etcdhttp.nph_notFound_fnFor (H : http.HttpNet GF) (hNF : http.NotFound.spec H) (a : GoString)
    (Rs : IProp GF) (hAns : etcdhttp.peerMuxAnsOk (H.proto a)) (pats : List GoString)
    (hL : go!"/leases" ∈ pats) :
    ⊢ http.handlerFnFor H a Rs pats go!"/" (functions _root_.Perennial.net.http.NotFound []) := by
  unfold http.handlerFnFor
  iintro !> %wi %r %R %γk %rd - %Hr #Hreq - - Hw Hhd %Hfl HRs
  iapply (hNF (GoInterface.ok wi) r a R γk) $$ [Hw Hhd] [HRs]
  · iframe Hw
    isplitr
    · imodintro; iapply (hAns.1 R γk (http.muxRoute_root_ne_leases hL Hr.2))
    · iunfold http.hdrsReady
      iexists []
      iframe Hhd
      ipureintro
      exact ⟨hAns.2.2.1 R, http.respHdrsOk_nil⟩
  iintro !> Hw
  iframe HRs
  iunfold http.handlerDone
  ileft
  iexists _, _
  iexact Hw

theorem etcdhttp.newPeerHandler.wp_proof
    (hNSM : http.NewServeMux_spec (GF := GF))
    (hHdl : http.Handle_spec (GF := GF))
    (hHF : http.HandleFunc_spec (GF := GF))
    (hMux : ∀ H : http.HttpNet GF, http.mux_handlerOk_spec H)
    (hNF : ∀ H : http.HttpNet GF, http.NotFound.spec H)
    (hCl : EtcdServer.Cluster.spec (GF := GF) (hG := hG)) :
    etcdhttp.newPeerHandler.spec (GF := GF) := by
  intro hgo H a Rs lg sp cl raftH leaseH hashH dgH hAns hRaftReg hLeaseReg
  wp_start as ⟨#Hlg, #Hcl, #Hmem, #Hpro, #Hver, #Hraft, #Hlease, #Hhash, #Hdg⟩
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlg
  ihave #Hpkgs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  wp_auto
  rw [decide_eq_false Hlgnn]
  wp_auto
  wp_apply hCl sp cl $$ []
  · iframe #
  (try wp_auto)
  -- `newPeerMembersHandler(lg, s.Cluster())`, as translated
  wp_func_call
  wp_call
  wp_auto
  wp_alloc hm as Hhm
  ipersist Hhm
  wp_auto
  -- `newPeerMemberPromoteHandler(lg, s)`, as translated
  wp_func_call
  wp_call
  wp_auto
  wp_apply hCl sp cl $$ []
  · iframe #
  (try wp_auto)
  wp_alloc hpm as Hhpm
  ipersist Hhpm
  wp_auto
  unfold http.NewServeMux_spec at hNSM
  unfold http.Handle_spec at hHdl
  have hHF' := hHF hgo
  wp_apply hNSM as %m Hm
  (try wp_auto)
  ihave Hinv := etcdhttp.nphMuxInv_init H a Rs m $$ Hm
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp $$ []
  · iPkgInit
  ihave Hri : (go_etcd_io.etcd.server.v3.etcdserver.api.rafthttp.rafthttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hrpkg
  icases Hri with ⟨-, -, #HRP, -⟩
  ihave #Hlpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease.leasehttp $$ []
  · iPkgInit
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leasehttp.leasehttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hlpkg
  icases Hli with ⟨#HLP, #HLIP, -⟩
  -- `mux.HandleFunc("/", http.NotFound)`
  wp_bind (App (App (Val _) (Val _)) (Val _))
  iapply (etcdhttp.nphMuxInv_handleFunc hHF hgo H a Rs m [] go!"/" _
    (by unfold http.litPathPat; decide) etcdhttp.nph_notFound_ne_nil (by simp))
  isplitl [Hinv]
  · iexact Hinv
  isplitr
  · iintro !> %pats %hLp
    iapply (etcdhttp.nph_notFound_fnFor H (hNF H) a Rs hAns pats hLp)
  inext
  iintro Hinv
  wp_auto
  -- `mux.Handle(rafthttp.RaftPrefix, raftHandler)`
  wp_bind (App (App (Val _) (Val _)) (Val _))
  iapply (etcdhttp.nphMuxInv_handle hHdl H a Rs m [go!"/"] go!"/raft" raftH
    (by unfold http.litPathPat; decide) hRaftReg (by decide))
  isplitl [Hinv]
  · iexact Hinv
  isplitr
  · iintro !> %pats
    iapply etcdhttp.raftRouteOk_raft
    iexact Hraft
  inext
  iintro Hinv
  wp_auto
  -- `mux.Handle(rafthttp.RaftPrefix+"/", raftHandler)`
  wp_bind (App (App (Val _) (Val _)) (Val _))
  iapply (etcdhttp.nphMuxInv_handle hHdl H a Rs m [go!"/raft", go!"/"] (go!"/raft" ++ go!"/") raftH
    (by unfold http.litPathPat; decide) hRaftReg (by decide))
  isplitl [Hinv]
  · iexact Hinv
  isplitr
  · iintro !> %pats
    iapply etcdhttp.raftRouteOk_raftSl
    iexact Hraft
  inext
  iintro Hinv
  wp_auto
  -- `mux.Handle(peerMembersPath, peerMembersHandler)`
  wp_bind (App (App (Val _) (Val _)) (Val _))
  iapply (etcdhttp.nphMuxInv_handle hHdl H a Rs m [go!"/raft" ++ go!"/", go!"/raft", go!"/"] go!"/members"
    _ (by unfold http.litPathPat; decide) (http.handlerRegOk_ptr _ hm) (by decide))
  isplitl [Hinv]
  · iexact Hinv
  isplitr
  · iintro !> %pats
    iunfold etcdhttp.membersRouteOk at Hmem
    iunfold membersPath at Hmem
    ihave Hx := Hmem $$ %hm %_ Hhm %(And.intro rfl rfl) %pats
    iexact Hx
  inext
  iintro Hinv
  wp_auto
  -- `mux.Handle(peerMemberPromotePrefix, peerMemberPromoteHandler)`
  wp_bind (App (App (Val _) (Val _)) (Val _))
  iapply (etcdhttp.nphMuxInv_handle hHdl H a Rs m
    [go!"/members", go!"/raft" ++ go!"/", go!"/raft", go!"/"] go!"/members/promote/"
    _ (by unfold http.litPathPat; decide) (http.handlerRegOk_ptr _ hpm) (by decide))
  isplitl [Hinv]
  · iexact Hinv
  isplitr
  · iintro !> %pats
    iunfold etcdhttp.promoteRouteOk at Hpro
    iunfold etcdhttp.promotePat at Hpro
    ihave Hx := Hpro $$ %hpm %_ Hhpm %(And.intro rfl (And.intro rfl rfl)) %pats
    iexact Hx
  inext
  iintro Hinv
  wp_auto
  -- `if leaseHandler != nil { mux.Handle(LeasePrefix, …); mux.Handle(LeaseInternalPrefix, …) }`
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
      etcdhttp.nphMuxInv H a Rs m [go!"/leases/internal", go!"/leases", go!"/members/promote/", go!"/members",
        go!"/raft" ++ go!"/", go!"/raft", go!"/"] ∗ leaseHandler_ptr ↦ leaseH ∗ mux_ptr ↦ m)))
    $$ [Hinv leaseHandler mux]
  · cases leaseH with
    | nil =>
      obtain ⟨_, hh, _⟩ := hLeaseReg
      cases hh
    | ok li =>
      iunfold etcdhttp.routeOk at Hlease
      icases Hlease with (%hn | ⟨%hreg, #Hl⟩)
      · cases hn
      ihave ⟨#Hl1, #Hl2⟩ := etcdhttp.nph_route_head H a Rs _ _ _ $$ Hl
      ihave ⟨#Hl2, -⟩ := etcdhttp.nph_route_head H a Rs _ _ _ $$ Hl2
      split
      · rename_i h1 _; cases h1
      · rename_i _ h2; cases h2
      wp_auto
      wp_bind (App (App (Val _) (Val _)) (Val _))
      iapply (etcdhttp.nphMuxInv_handle hHdl H a Rs m
        [go!"/members/promote/", go!"/members", go!"/raft" ++ go!"/", go!"/raft", go!"/"] go!"/leases"
        _ (by unfold http.litPathPat; decide) hreg (by decide))
      isplitl [Hinv]
      · iexact Hinv
      isplitr
      · iexact Hl1
      inext
      iintro Hinv
      wp_auto
      wp_bind (App (App (Val _) (Val _)) (Val _))
      iapply (etcdhttp.nphMuxInv_handle hHdl H a Rs m
        [go!"/leases", go!"/members/promote/", go!"/members", go!"/raft" ++ go!"/", go!"/raft", go!"/"]
        go!"/leases/internal" _ (by unfold http.litPathPat; decide) hreg (by decide))
      isplitl [Hinv]
      · iexact Hinv
      isplitr
      · iexact Hl2
      inext
      iintro Hinv
      wp_auto
      isplitl []
      · ipureintro; rfl
      iframe
  iintro %v ⟨%Hv, Hinv, leaseHandler, mux⟩
  subst Hv
  wp_auto
  -- `if downgradeEnabledHandler != nil { mux.Handle("/downgrade/enabled", …) }`
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
      etcdhttp.nphMuxInv H a Rs m [go!"/downgrade/enabled", go!"/leases/internal", go!"/leases", go!"/members/promote/", go!"/members",
        go!"/raft" ++ go!"/", go!"/raft", go!"/"] ∗ downgradeEnabledHandler_ptr ↦ dgH ∗ mux_ptr ↦ m)))
    $$ [Hinv downgradeEnabledHandler mux]
  · cases dgH with
    | nil =>
      wp_auto
      isplitl []
      · ipureintro; rfl
      iframe
      iapply (etcdhttp.nphMuxInv_mono_cons _ _ _ _ _ go!"/downgrade/enabled" (by decide))
      iexact Hinv
    | ok li =>
      iunfold etcdhttp.routeOk at Hdg
      icases Hdg with (%hn | ⟨%hreg, #Hl⟩)
      · cases hn
      ihave ⟨#Hl1, -⟩ := etcdhttp.nph_route_head H a Rs _ _ _ $$ Hl
      iunfold dgPath at Hl1
      split
      · rename_i h1 _; cases h1
      · rename_i _ h2; cases h2
      wp_auto
      wp_bind (App (App (Val _) (Val _)) (Val _))
      iapply (etcdhttp.nphMuxInv_handle hHdl H a Rs m [go!"/leases/internal", go!"/leases", go!"/members/promote/", go!"/members",
        go!"/raft" ++ go!"/", go!"/raft", go!"/"] go!"/downgrade/enabled"
        _ (by unfold http.litPathPat; decide) hreg (by decide))
      isplitl [Hinv]
      · iexact Hinv
      isplitr
      · iexact Hl1
      inext
      iintro Hinv
      wp_auto
      isplitl []
      · ipureintro; rfl
      iframe
  iintro %v ⟨%Hv, Hinv, downgradeEnabledHandler, mux⟩
  subst Hv
  wp_auto
  -- `if hashKVHandler != nil { mux.Handle("/members/hashkv", …) }`
  wp_bind (If _ _ _)
  iapply (wp_wand (Φ := fun v => iprop(⌜v = executeVal⌝ ∗
      etcdhttp.nphMuxInv H a Rs m [go!"/members/hashkv", go!"/downgrade/enabled", go!"/leases/internal", go!"/leases", go!"/members/promote/", go!"/members",
        go!"/raft" ++ go!"/", go!"/raft", go!"/"] ∗ hashKVHandler_ptr ↦ hashH ∗ mux_ptr ↦ m)))
    $$ [Hinv hashKVHandler mux]
  · cases hashH with
    | nil =>
      wp_auto
      isplitl []
      · ipureintro; rfl
      iframe
      iapply (etcdhttp.nphMuxInv_mono_cons _ _ _ _ _ go!"/members/hashkv" (by decide))
      iexact Hinv
    | ok li =>
      iunfold etcdhttp.routeOk at Hhash
      icases Hhash with (%hn | ⟨%hreg, #Hl⟩)
      · cases hn
      ihave ⟨#Hl1, -⟩ := etcdhttp.nph_route_head H a Rs _ _ _ $$ Hl
      iunfold hkvPath at Hl1
      split
      · rename_i h1 _; cases h1
      · rename_i _ h2; cases h2
      wp_auto
      wp_bind (App (App (Val _) (Val _)) (Val _))
      iapply (etcdhttp.nphMuxInv_handle hHdl H a Rs m [go!"/downgrade/enabled", go!"/leases/internal", go!"/leases", go!"/members/promote/", go!"/members",
        go!"/raft" ++ go!"/", go!"/raft", go!"/"] go!"/members/hashkv"
        _ (by unfold http.litPathPat; decide) hreg (by decide))
      isplitl [Hinv]
      · iexact Hinv
      isplitr
      · iexact Hl1
      inext
      iintro Hinv
      wp_auto
      isplitl []
      · ipureintro; rfl
      iframe
  iintro %v ⟨%Hv, Hinv, hashKVHandler, mux⟩
  subst Hv
  wp_auto
  -- `mux.HandleFunc(versionPath, versionHandler(s, serveVersion))`
  iunfold etcdhttp.verRouteOk at Hver
  wp_apply Hver as %f ⟨%hf, #Hf⟩
  iunfold etcdhttp.verPath at Hf
  (try wp_auto)
  wp_bind (App (App (Val _) (Val _)) (Val _))
  iapply (etcdhttp.nphMuxInv_handleFunc hHF hgo H a Rs m
    [go!"/members/hashkv", go!"/downgrade/enabled", go!"/leases/internal", go!"/leases", go!"/members/promote/",
      go!"/members", go!"/raft" ++ go!"/", go!"/raft", go!"/"] go!"/version" f
    (by unfold http.litPathPat; decide) hf (by decide))
  isplitl [Hinv]
  · iexact Hinv
  isplitr
  · iintro !> %pats %_
    iapply Hf
  inext
  iintro Hinv
  wp_auto
  iapply HΦ
  iapply (etcdhttp.nphMuxInv_handlerOk H (hMux H) hgo a Rs hAns m
    [go!"/version", go!"/members/hashkv", go!"/downgrade/enabled", go!"/leases/internal", go!"/leases",
      go!"/members/promote/", go!"/members", go!"/raft" ++ go!"/", go!"/raft", go!"/"] (by decide))
  iexact Hinv

end proof

end EtcdGrove
end Perennial
