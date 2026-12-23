/-
Proofs of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/restart/raftSwap.lean` (restart3 C3,
2026-11-15): `ServeHTTP` (lock, read `sw.h`, the slot token traded for a copy of the current
incarnation's resource, `sw_enter`; unlock; the incarnation's handler, `http.handlerOk`'s invocation;
the copy traded back for the token, `sw_exit`) and `set` (lock, the new incarnation installed,
`sw_install`; `sw.h` stored; unlock). Lean-first (no Rocq counterpart). (2026-12-04) The closed swap
(`sw.h` nil): `ServeHTTP` answers `503` (`respWriteHeader_spec`) with the slot token kept; otherwise
`sw.busy++` before the call and the deferred `leave` (`sw.busy--`) after it, on both outcomes; `close`
(lock, `sw.h = nil`, the wait on `sw.busy`, unlock).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.restart.raftSwap
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Perennial.Proof.time.Link

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_restart

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.restart.Assumptions]

set_option goose.wp.extras true in
theorem raftSwap.ServeHTTP.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (hWriteHeader : ∀ H : http.HttpNet GF, http.respWriteHeader_spec H)
    (wp_leave : raftSwap.leave.spec (GF := GF) (hG := hG)) :
    raftSwap.ServeHTTP.spec (GF := GF) (hG := hG) := by
  intro sw γS γn a wi r R γk rd
  iintro #Hpkg #Hsw #Hra %Hh #Hreq Htk Hbody Hw Hhd %Hfl Htok
  ihave #Hsw' := Hsw
  iunfold swapOk at Hsw'
  icases Hsw' with ⟨%Hn, %mu, #Hmu, #Hlock, #HG⟩
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  rw [method_unfold (t := go.GoType.PointerType
    github_com.mit_pdos.etcd_grove.examples.etcd.restart.raftSwap.ty) (m := go!"ServeHTTP")]
  wp_pures
  (try wp_auto)
  wp_apply wp_with_defer as %defer Hdefer
  (try wp_auto)
  -- `sw.mu.Lock()`
  icases Hlock with ⟨%γHlock, #Hlock⟩
  wp_apply (lc := 1) (wp_Lock _ mu (swLock sw γS γn a)) $$ [$Hlock] as ⟨Hown, Hinv⟩
  iunfold swLock at Hinv
  icases Hinv with ⟨%h, %busy, %c, %b, %τ, Hhf, Hbusy, Hcur, Hh⟩
  -- `h := sw.h`; `if h == nil`
  wp_auto
  icases Hh with (%Hnil | #Hh)
  · -- closed: `sw.mu.Unlock()`, `w.WriteHeader(503)`, no handler called
    subst Hnil
    wp_auto
    wp_apply (wp_Unlock _ mu (swLock sw γS γn a)) $$ [Hown Hhf Hbusy Hcur]
    · iframe; iframe #
      inext
      iunfold swLock
      iexists interface.nil, busy, c, b, τ
      iframe
      ileft; ipureintro; rfl
    wp_apply (hWriteHeader (raftHttpNet (netRh γn)) _ wi a R γk (W64 503) rfl) $$ [$Hw Hhd] as Hw
    · simp only [raftHttpNet]
      isplitr
      · imodintro
        iapply raftProto_resp_of' <;> first | decide |
          exact fun _ => ⟨membersBodyOk_nil, membersElemsOk_of_head _ (by simp)⟩ | exact fun _ => by simp
      isplitr
      · ipureintro; decide
      simp only [http.hdrsReady]
      iexists _; iframe; ipureintro; exact ⟨verHdrOk_nil, http.respHdrsOk_nil⟩
    (try wp_auto)
    iframe Htok
    iunfold http.handlerDone
    ileft; iexists _, _; iexact Hw
  -- open: the handler is the current incarnation's
  ihave %Hnn : ⌜h ≠ interface.nil⌝ $$ [Hh]
  · iunfold http.handlerOk at Hh
    icases Hh with ⟨%hi, %Hhi, -⟩
    ipureintro; rw [Hhi]; intro he; cases he
  iunfold http.handlerOk at Hh
  icases Hh with ⟨%hi, %Hhi, #Hwp⟩
  subst Hhi
  wp_auto
  -- `sw.busy++`; the slot token for a copy of the current incarnation's resource
  imod sw_enter γS γn c b τ $$ [Hcur Htok Hlc1] with ⟨Hcur, Hcp, Hrc⟩
  · iframe; iframe #
  -- `sw.mu.Unlock()`
  wp_apply (wp_Unlock _ mu (swLock sw γS γn a)) $$ [Hown Hhf Hbusy Hcur]
  · iframe; iframe #
    inext
    iunfold swLock
    iexists GoInterface.ok hi, _, c, b, τ
    iframe
    iright
    iunfold http.handlerOk
    iexists hi
    isplitr
    · ipureintro; rfl
    iexact Hwp
  -- `defer sw.leave()`; `h.ServeHTTP(w, r)`, with the copy
  (try wp_auto)
  ihave Hcall := Hwp $$ %wi %r %R %γk %rd Hra %Hh Hreq Htk Hbody Hw Hhd %Hfl Hcp
  wp_bind (App (App (Val _) (Val _)) (Val _))
  iapply wp_wand $$ Hcall
  iintro %v ⟨Hcp, Hdone⟩
  -- the copy back for the slot token
  imod sw_exit γS γn c b τ $$ [Hrc Hcp] with Htok
  · iframe; iframe #
  cases hp : v.isPanic
  · -- the handler returned: the deferred `sw.leave()`, and `ServeHTTP` returns
    wp_auto
    wp_apply (wp_leave sw γS γn a)
    · iframe #
    (try wp_auto)
    iframe Htok
    iunfold http.handlerDone at Hdone
    iunfold http.handlerDone
    icases Hdone with (H | ⟨%Hp, -⟩ | ⟨-, Hw⟩)
    · ileft; iexact H
    · rw [hp] at Hp; cases Hp
    · iright; iright; iframe Hw; ipureintro; exact isPanic_intoVal _
  · -- the handler panicked: the deferred `sw.leave()`, and the panic unwinds `ServeHTTP` (`http.Serve`
    -- recovers it)
    obtain ⟨p, rfl⟩ := val.isPanic_eq_true hp
    wp_auto
    cases hpp : p.isPanic
    · -- the deferred `sw.leave()`, then the panic raised again
      -- the handler `λ: "$p", …` applied to the panic's value (a step `wp_auto` does not take: the
      -- evaluation context needs the value not to be a panic itself, `hpp`)
      wp_bind (Rec _ _ _)
      iapply (Iris.ProgramLogic.wp_pure_step_later (Hexec := pure_recc _ _ _) trivial)
      inext; iintro -
      iapply wp_value'
      iapply (Iris.ProgramLogic.wp_pure_step_later (Hexec := pure_beta _ _ _ p) hpp)
      inext; iintro -
      (try wp_auto)
      wp_apply (wp_leave sw γS γn a)
      · iframe #
      (try wp_auto)
      iframe
    · -- (a panic's value is never itself a panic; if it were, it would unwind here)
      obtain ⟨p', rfl⟩ := val.isPanic_eq_true hpp
      (try wp_auto)
      iframe Htok
      iunfold http.handlerDone at Hdone
      iunfold http.handlerDone
      icases Hdone with (H | ⟨-, H⟩ | ⟨%h, -⟩)
      · ileft; iexact H
      · iright; ileft; iframe H; ipureintro; rfl
      · cases h

theorem raftSwap.leave.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    raftSwap.leave.spec (GF := GF) (hG := hG) := by
  intro sw γS γn a
  wp_start as #Hsw
  iunfold swapOk at Hsw
  icases Hsw with ⟨%Hn, %mu, #Hmu, #Hlock, #HG⟩
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  -- `sw.mu.Lock()`
  icases Hlock with ⟨%γHlock, #Hlock⟩
  wp_apply (wp_Lock _ mu (swLock sw γS γn a)) $$ [$Hlock] as ⟨Hown, Hinv⟩
  iunfold swLock at Hinv
  icases Hinv with ⟨%h, %busy, %c, %b, %τ, Hhf, Hbusy, Hcur, #Hh⟩
  -- `sw.busy--`
  wp_auto
  -- `sw.mu.Unlock()`
  wp_apply (wp_Unlock _ mu (swLock sw γS γn a)) $$ [Hown Hhf Hbusy Hcur]
  · iframe; iframe #
    inext
    iunfold swLock
    iexists h, _, c, b, τ
    iframe; iframe #
  iapply HΦ
  itrivial

theorem raftSwap.close.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    raftSwap.close.spec (GF := GF) (hG := hG) := by
  intro sw γS γn a
  wp_start as #Hsw
  iunfold swapOk at Hsw
  icases Hsw with ⟨%Hn, %mu, #Hmu, #Hlock, #HG⟩
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Ptime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  wp_auto
  -- `sw.mu.Lock()`
  icases Hlock with ⟨%γHlock, #Hlock⟩
  wp_apply (wp_Lock _ mu (swLock sw γS γn a)) $$ [$Hlock] as ⟨Hown, Hinv⟩
  iunfold swLock at Hinv
  icases Hinv with ⟨%h, %busy, %c, %b, %τ, Hhf, Hbusy, Hcur, -⟩
  -- `sw.h = nil`
  wp_auto
  ihave Hl : swLock sw γS γn a $$ [Hhf Hbusy Hcur]
  · iunfold swLock
    iexists interface.nil, busy, c, b, τ
    iframe
    ileft; ipureintro; rfl
  -- `for sw.busy != 0 { sw.mu.Unlock(); time.Sleep(time.Millisecond); sw.mu.Lock() }`, under the lock
  wp_for
  iunfold swLock at Hl
  icases Hl with ⟨%h', %busy', %c', %b', %τ', Hhf, Hbusy, Hcur, Hh⟩
  wp_auto
  wp_if_destruct
  · wp_apply (wp_Unlock _ mu (swLock sw γS γn a)) $$ [Hown Hhf Hbusy Hcur Hh]
    · iframe; iframe #
      inext
      iunfold swLock
      iexists h', busy', c', b', τ'
      iframe
    wp_apply time.wp_Sleep
    wp_apply (wp_Lock _ mu (swLock sw γS γn a)) $$ [$Hlock] as ⟨Hown, Hl⟩
    wp_for_post
    iframe
  · split
    rotate_left
    · exfalso; cases hb : decide (busy' = 0#64) <;> simp_all
    (try wp_auto)
    wp_apply (wp_Unlock _ mu (swLock sw γS γn a)) $$ [Hown Hhf Hbusy Hcur Hh]
    · iframe; iframe #
      inext
      iunfold swLock
      iexists h', busy', c', b', τ'
      iframe
    (try wp_auto)
    iapply HΦ
    itrivial

theorem raftSwap.set.wp_proof
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    raftSwap.set.spec (GF := GF) (hG := hG) := by
  intro sw γS γn a h τ
  wp_start as ⟨#Hsw, #Hh, Hcp⟩
  iunfold swapOk at Hsw
  icases Hsw with ⟨%Hn, %mu, #Hmu, #Hlock, #HG⟩
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  -- `sw.mu.Lock()`
  icases Hlock with ⟨%γHlock, #Hlock⟩
  wp_apply (wp_Lock _ mu (swLock sw γS γn a)) $$ [$Hlock] as ⟨Hown, Hinv⟩
  iunfold swLock at Hinv
  icases Hinv with ⟨%h0, %busy, %c, %b, %τ0, Hhf, Hbusy, Hcur, -⟩
  -- the new incarnation installed
  have Hins := sw_install (GF := GF) γS γn c b τ0 τ
  rw [Hn] at Hins
  imod Hins $$ [Hcur Hcp] with ⟨%c', %b', Hcur⟩
  · iframe; iframe #
  -- `sw.h = h`
  wp_auto
  -- `sw.mu.Unlock()`
  wp_apply (wp_Unlock _ mu (swLock sw γS γn a)) $$ [Hown Hhf Hbusy Hcur]
  · iframe; iframe #
    inext
    iunfold swLock
    iexists h, busy, c', b', τ
    iframe
    iright; iexact Hh
  iapply HΦ
  itrivial

end proof

end etcd_restart
end EtcdGrove
end Perennial
