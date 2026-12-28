/-
**The HTTP protocol of a member's health address, and how a healthy answer is tied to its request** (Lean-first, #102
item 9, 2026-12-22). Over plain HTTP nothing of a request but its ticket `γk` (`http.reqTicket`) reaches both ends, so
the client says what it knew before the request in a table keyed by the ticket:

* `healthTabAt γt γk`: the table's invariant. A ticket's entry `n` says that the store had reached revision `n` before
  the request; it comes with a read update that proves it of any later state. The entries are for ever.
* `healthTab_ask`: the client enters its request, at a fresh ticket, before sending it.
* `healthTab_get`: the member looks a request up; one of no entry (from a client that says nothing) is entered at `0`.
* `healthFr γt g t`: what a completed linearizable read says of the request `t`: the member whose floor is `g`
  (`kvFloorSeen`) has reached the entry's revision, and so never answers a client with an older state again.
* `healthProtoOf fl Fr`: the address's protocol: `200` of an endpoint that makes a linearizable read only with `Fr` of the
  request; never `503` of the checks that read nothing (`etcdhttp.healthSurePaths`); and at `fl = false` never `503` of
  those that make a serializable read (`etcdhttp.healthSerPaths`), which may fail with auth on (a check reads as root) or
  once the member has stopped. It asks nothing of a request. `healthProto fl γt g` is it at `healthFr γt g`; a start that
  keeps no floor uses it at `True`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.HealthServe
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KvFloorName
public import Perennial.Ghost.GhostMap

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.Std Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- The table's namespace. -/
def healthTabN : Namespace := nroot .@ "health_requests"

section proto
variable {GF : BundledGFunctors} [AllG GF]

/-- **What `200` says of the request `t`** (persistent; see the file header). -/
def healthFr (γt : GName) (g : Option GName) (t : GName) : IProp GF :=
  iprop(□ ∀ n : Nat, ghostMapElem γt t .discard n -∗ kvFloorSeen g (n + 1))

instance healthFr_persistent (γt : GName) (g : Option GName) (t : GName) :
    Persistent (healthFr (GF := GF) γt g t) := by
  unfold healthFr; infer_instance

/-- **The protocol of a member's health address** (see the file header), `Fr` what a completed linearizable read says of
the request, `fl` whether a serializable check may fail: the deployment's auth is on, or the member may stop. -/
def healthProtoOf (fl : Bool) (Fr : GName → IProp GF) [∀ t, Persistent (Fr t)] : http.Proto GF where
  req _ _ := iprop(True)
  req_pers _ _ := inferInstance
  resp R t st _ := iprop(□ ((⌜R.path ∈ etcdhttp.healthLinPaths ∧ st = W64 200⌝ -∗ Fr t) ∧
    ⌜(fl = false → R.path ∈ etcdhttp.healthSerPaths → st ≠ W64 503) ∧
      (R.path ∈ etcdhttp.healthSurePaths → st ≠ W64 503)⌝))
  resp_pers _ _ _ _ := inferInstance
  rhdr _ _ := True
  streamed _ := False
  sreq _ _ _ _ := iprop(True)
  sreq_pers _ _ _ _ := inferInstance

/-- The protocol of a member that keeps a floor, over the request table `γt` and the floor `g`. -/
abbrev healthProto (au : Bool) (γt : GName) (g : Option GName) : http.Proto GF := healthProtoOf au (healthFr γt g)

/-- An answer that is neither `200` nor `503` says nothing. -/
theorem healthProto_resp_other (au : Bool) (Fr : GName → IProp GF) [∀ t, Persistent (Fr t)] (R : http.HReq) (t : GName) (st : w64) (w : List w8)
    (h2 : st ≠ W64 200) (h5 : st ≠ W64 503) : ⊢ (healthProtoOf au Fr).resp R t st w := by
  simp only [healthProtoOf]
  imodintro
  isplit
  · iintro %h; exact absurd h.2 h2
  · ipureintro; exact ⟨fun _ _ => h5, fun _ => h5⟩

theorem healthProto_srvOk (au : Bool) (Fr : GName → IProp GF) [∀ t, Persistent (Fr t)] : (healthProtoOf au Fr).srvOk := by
  refine ⟨fun R t st w h => ?_, fun _ => trivial⟩
  have hs : st ≠ W64 200 ∧ st ≠ W64 503 := by
    simp only [http.srvAnswers, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, _root_.or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h <;> (rw [h.1]; exact ⟨by decide, by decide⟩)
  exact healthProto_resp_other au Fr R t st w hs.1 hs.2

theorem healthProto_namesOnlyOk (au : Bool) (Fr : GName → IProp GF) [∀ t, Persistent (Fr t)] : (healthProtoOf au Fr).namesOnlyOk := by
  intro R _
  refine ⟨fun h => h, fun t => ?_⟩
  exact true_intro

/-- What a client learns of a healthy answer to its own request. -/
theorem healthProto_fresh (au : Bool) (γt : GName) (g : Option GName) (R : http.HReq) (t : GName) (w : List w8) (n : Nat)
    (h : R.path ∈ etcdhttp.healthLinPaths) :
    (healthProto (GF := GF) au γt g).resp R t (W64 200) w ∗ ghostMapElem γt t .discard n ⊢ kvFloorSeen g (n + 1) := by
  simp only [healthProto, healthProtoOf]
  iintro ⟨#H, #Hn⟩
  icases H with ⟨H, -⟩
  ihave #Hf := H $$ %(And.intro h trivial)
  iunfold healthFr at Hf
  iapply Hf $$ %n Hn

/-- A check of the member's own state answers no `503`, unless it reads the store and may fail. -/
theorem healthProto_sure (fl : Bool) (γt : GName) (g : Option GName) (R : http.HReq) (t : GName) (st : w64) (w : List w8)
    (h : (fl = false ∧ R.path ∈ etcdhttp.healthSerPaths) ∨ R.path ∈ etcdhttp.healthSurePaths) :
    (healthProto (GF := GF) fl γt g).resp R t st w ⊢ ⌜st ≠ W64 503⌝ := by
  simp only [healthProto, healthProtoOf]
  iintro #H
  icases H with ⟨-, %h5⟩
  ipureintro; exact h.elim (fun h => h5.1 h.1 h.2) h5.2

end proto

section plain
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF]

/-- **The health address of the member `m`, if it has one, set to the protocol that promises nothing of a member's
state** (persistent): what a start that keeps no floor gives its members. -/
def healthAddrPlain (au : Bool) (a : GoString) : IProp GF :=
  iprop(⌜a ≠ []⌝ → http.httpProtoAtG (Gg := Gg) a (healthProtoOf au (fun _ => iprop(True))))

instance healthAddrPlain_persistent (au : Bool) (a : GoString) : Persistent (healthAddrPlain (GF := GF) au a) := by
  unfold healthAddrPlain; infer_instance

end plain

section mux
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.etcdhttp.Assumptions]

/-- **The protocol admits every health endpoint's answers**, `fl` whether a serializable check may fail. -/
theorem healthProto_addrOk (fl : Bool) (Fr : GName → IProp GF) [∀ t, Persistent (Fr t)] :
    etcdhttp.healthAddrOk (healthProtoOf fl Fr) fl Fr := by
  -- an endpoint without a linearizable read, whose failure `b` allows
  have hs : ∀ (b : Bool) (p : GoString), p ∉ etcdhttp.healthLinPaths →
      (b = true → fl = true ∧ p ∉ etcdhttp.healthSurePaths) →
      etcdhttp.healthProtoOk (healthProtoOf fl Fr) p (etcdhttp.healthSure b) := by
    intro b p hnl hb R hR
    rw [← hR] at hnl hb
    refine ⟨fun t w => ⟨healthProto_resp_other fl Fr R t _ w (by decide) (by decide), ?_, ?_⟩, fun _ _ => trivial⟩
    · simp only [healthProtoOf]
      iintro - !>
      isplit
      · iintro %h; exact absurd h.1 hnl
      · ipureintro; exact ⟨fun _ _ => by decide, fun _ => by decide⟩
    · cases b <;> simp only [etcdhttp.healthSure, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
      · iintro #H
        iexfalso; iexact H
      · obtain ⟨hfl, hns⟩ := hb rfl
        simp only [healthProtoOf]
        iintro - !>
        isplit
        · iintro %h; exact absurd h.1 hnl
        · ipureintro; exact ⟨fun h => absurd (hfl.symm.trans h) (by decide), fun h => absurd h hns⟩
  refine ⟨?_, ?_, ?_⟩
  · intro p hp R hR
    have hns : R.path ∉ etcdhttp.healthSerPaths ∧ R.path ∉ etcdhttp.healthSurePaths := by
      rw [hR]
      simp only [etcdhttp.healthLinPaths, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    refine ⟨fun t w => ⟨healthProto_resp_other fl Fr R t _ w (by decide) (by decide), ?_, ?_⟩, fun _ _ => trivial⟩
    · simp only [healthProtoOf, etcdhttp.healthLin, ↓reduceIte]
      iintro #H !>
      isplit
      · iintro -; iexact H
      · ipureintro; exact ⟨fun _ h => absurd h hns.1, fun h => absurd h hns.2⟩
    · simp only [healthProtoOf]
      iintro - !>
      isplit
      · iintro %h; exact absurd h.2 (by decide)
      · ipureintro; exact ⟨fun _ h => absurd h hns.1, fun h => absurd h hns.2⟩
  · intro p hp
    have h : p ∉ etcdhttp.healthLinPaths ∧ p ∉ etcdhttp.healthSurePaths := by
      simp only [etcdhttp.healthSerPaths, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
      rcases hp with rfl | rfl | rfl <;> decide
    exact hs fl p h.1 fun h' => ⟨h', h.2⟩
  · intro p hp
    have h : p ∉ etcdhttp.healthLinPaths := by
      simp only [etcdhttp.healthSurePaths, List.mem_cons, List.not_mem_nil, _root_.or_false] at hp
      rcases hp with rfl | rfl <;> decide
    exact hs false p h fun h' => absurd h' (by decide)

/-- **The protocol admits the mux's own answers.** -/
theorem healthProto_muxAnsOk (au : Bool) (Fr : GName → IProp GF) [∀ t, Persistent (Fr t)] :
    etcdhttp.healthMuxAnsOk (healthProtoOf au Fr) :=
  ⟨fun R t => healthProto_resp_other au Fr R t _ _ (by decide) (by decide),
    fun R t w _ => healthProto_resp_other au Fr R t _ w (by decide) (by decide), fun _ => trivial, fun _ _ => trivial⟩

/-- **A started member serves its health endpoints at an address of the protocol `healthProtoOf`**, from its views and
what a completed linearizable read says there. `nv`: the member never stops, as one whose serializable checks never fail
must. -/
theorem healthServeAt_of (hAlarms : EtcdServer.Alarms.spec (GF := GF) (hG := hG)) (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (fl nv : Bool) (hnv : fl = false → nv = true) (a : GoString)
    (Fr : GName → IProp GF) [∀ t, Persistent (Fr t)] :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ etcdhttp.healthReadSrv s E ρ γr fl ∗
      srvRevokeBuilt s E ∗ srvReqPools s E γr nv ∗ etcdhttp.healthFreshAt E γr (W64 0) Fr ∗
      http.httpProtoAtG (Gg := hG.goose_globalGS) a (healthProtoOf fl Fr) ⊢ |==> etcdhttp.healthServeAt s a := by
  iintro ⟨#Hpkg, #Hrd, #Hrv, #Hrp, #Hfr, #Ha⟩
  imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
  imodintro
  ihave #Hsrv := etcdhttp.healthSrv_of_read hAlarms s E ρ γr fl $$ []
  · ihave #Hrd' := Hrd
    iunfold etcdhttp.healthReadSrv at Hrd'
    icases Hrd' with ⟨#Hq, #Hr, -⟩
    iframe #
  iunfold etcdhttp.healthServeAt
  iexists (healthProtoOf fl Fr), E, ρ, γr, fl, nv, (W64 0), Fr
  isplitr
  · ipureintro; exact ⟨⟨healthProto_addrOk _ _, healthProto_muxAnsOk _ _⟩, hnv⟩
  iframe Ha Hsrv Hfr Hrv Hrp
  iapply committedAtLeast_of_lb
  iExactEq H0; rfl

/-- The same at an address of the plain protocol, whose `200` says nothing of the member's state. -/
theorem healthServeAt_plain (hAlarms : EtcdServer.Alarms.spec (GF := GF) (hG := hG)) (s : Loc) (E : apply.AEnv GF)
    (ρ : ReqNames) (γr : ReadNames) (fl nv : Bool) (hnv : fl = false → nv = true) (a : GoString) (ha : a ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ etcdhttp.healthReadSrv s E ρ γr fl ∗
      srvRevokeBuilt s E ∗ srvReqPools s E γr nv ∗ healthAddrPlain fl a ⊢ |==> etcdhttp.healthServeAt s a := by
  iintro ⟨#Hpkg, #Hrd, #Hrv, #Hrp, #Ha⟩
  iapply healthServeAt_of hAlarms s E ρ γr fl nv hnv a (fun _ => iprop(True))
  iframe Hpkg Hrd Hrv Hrp
  isplitr
  · iapply etcdhttp.healthFreshAt_true
  iunfold healthAddrPlain at Ha
  iapply Ha; ipureintro; exact ha

end mux

section table
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **An entry `n`** (persistent): `0`, or a revision the store has reached, as a read update proves of its state. -/
def healthEntry (γk : KVNames) (n : Nat) : IProp GF :=
  iprop(⌜n = 0⌝ ∨ kvReadAu γk (fun σ => iprop(⌜n ≤ σ.rev⌝)))

instance healthEntry_persistent (γk : KVNames) (n : Nat) : Persistent (healthEntry (GF := GF) γk n) := by
  unfold healthEntry; infer_instance

/-- **The request table** (persistent; see the file header). -/
def healthTabAt (γt : GName) (γk : KVNames) : IProp GF :=
  inv healthTabN iprop(∃ m : GMap GName Nat, ghostMapAuth γt 1 m ∗
    □ ∀ (t : GName) (n : Nat), ⌜m.lookup t = some n⌝ → ghostMapElem γt t .discard n ∗ healthEntry γk n)

instance healthTabAt_persistent (γt : GName) (γk : KVNames) : Persistent (healthTabAt (GF := GF) γt γk) := by
  unfold healthTabAt; infer_instance

theorem healthTab_alloc (γk : KVNames) (E : CoPset) : ⊢ |={E}=> ∃ γt, healthTabAt (GF := GF) γt γk := by
  imod ghost_map_alloc_empty (GF := GF) (K := GName) (V := Nat) with ⟨%γt, Ha⟩
  imod inv_alloc healthTabN E iprop(∃ m : GMap GName Nat, ghostMapAuth γt 1 m ∗
    □ ∀ (t : GName) (n : Nat), ⌜m.lookup t = some n⌝ → ghostMapElem γt t .discard n ∗ healthEntry (GF := GF) γk n)
      $$ [Ha] with #Hi
  · inext; iexists ∅; iframe Ha
    iintro !> %t %n %h
    simp at h
  imodintro; iexists γt; iunfold healthTabAt; iexact Hi

/-- One more entry. -/
private theorem healthTab_insert (γt : GName) (γk : KVNames) (m : GMap GName Nat) (t : GName) (n : Nat)
    (h : m.lookup t = none) (E : CoPset) :
    ghostMapAuth γt 1 m ∗ ▷ (□ ∀ (t : GName) (n : Nat), ⌜m.lookup t = some n⌝ →
        ghostMapElem γt t .discard n ∗ healthEntry (GF := GF) γk n) ∗ healthEntry γk n ⊢
      |={E}=> ghostMapElem γt t .discard n ∗ ▷ ∃ m' : GMap GName Nat, ghostMapAuth γt 1 m' ∗
        □ ∀ (t : GName) (n : Nat), ⌜m'.lookup t = some n⌝ → ghostMapElem γt t .discard n ∗ healthEntry γk n := by
  iintro ⟨Ha, #Hm, #He⟩
  imod ghost_map_insert_persist t n h $$ Ha with ⟨Ha, #Hel⟩
  imodintro
  iframe Hel
  inext
  iexists (m.insert t n)
  iframe Ha
  iintro !> %t' %n' %h'
  by_cases e : t = t'
  · subst e
    have h1 : (m.insert t n).lookup t = some n := GMap.lookup_insert m t n
    have e2 : n = n' := Option.some.inj (h1.symm.trans h')
    subst e2
    iframe Hel He
  · have h1 : (m.insert t n).lookup t' = m.lookup t' := GMap.lookup_insert_ne m n e
    iapply Hm
    ipureintro; exact h1.symm.trans h'

/-- **The client enters its request**: a fresh ticket (`http.reqTicket`, unfolded), with the revision `n` it knows of. -/
theorem healthTab_ask (γt : GName) (γk : KVNames) (n : Nat) (E : CoPset) (hE : ↑healthTabN ⊆ E) :
    healthTabAt γt γk ∗ healthEntry γk n ⊢ |={E}=> ∃ t, dghostVar t (DFrac.own 1) () ∗ ghostMapElem γt t .discard n := by
  iintro ⟨#Hi, #He⟩
  iunfold healthTabAt at Hi
  iinv Hi with H Hcl
  icases H with ⟨%m, >Ha, #Hm⟩
  imod dghostVar_alloc_strong (GF := GF) () (fun t => t ∉ m.toList.map Prod.fst)
    (pred_infinite_not_mem _) with ⟨%t, %ht, Ht⟩
  have h : m.lookup t = none := by
    cases e : m.lookup t with
    | none => rfl
    | some n' => exact absurd (List.mem_map_of_mem (f := Prod.fst) ((GMap.mem_toList _ _ _).2 e)) ht
  imod healthTab_insert γt γk m t n h _ $$ [$Ha $Hm $He] with ⟨#Hel, H⟩
  imod Hcl $$ H with -
  imodintro
  iexists t
  iframe Ht Hel

/-- **The member looks a request up**, entering it at `0` if its client said nothing. -/
theorem healthTab_get (γt : GName) (γk : KVNames) (t : GName) (E : CoPset) (hE : ↑healthTabN ⊆ E) :
    healthTabAt (GF := GF) γt γk ∗ £ 1 ⊢ |={E}=> ∃ n, ghostMapElem γt t .discard n ∗ healthEntry γk n := by
  iintro ⟨#Hi, Hlc⟩
  iunfold healthTabAt at Hi
  iinv Hi with H Hcl
  icases H with ⟨%m, >Ha, #Hm⟩
  cases h : m.lookup t with
  | none =>
    ihave #He : healthEntry (GF := GF) γk 0 $$ []
    · iunfold healthEntry; ileft; ipureintro; rfl
    imod healthTab_insert γt γk m t 0 h _ $$ [$Ha $Hm $He] with ⟨#Hel, H⟩
    imod Hcl $$ H with -
    imodintro
    iexists 0
    iframe Hel He
  | some n =>
    imod lc_fupd_elim_later $$ Hlc Hm with #Hm'
    imod Hcl $$ [Ha] with -
    · inext; iexists m; iframe Ha Hm
    imodintro
    iexists n
    iapply Hm'
    ipureintro; exact h

end table

end Perennial.EtcdGrove.etcd_dist
