/-
**The simple token provider meets the token provider's contract** (`tokenSimple`,
`simple_token.go`; the auth plan's S5b, 2026-10-24; `notes/decisions.md`, "S5b of the auth
plan"). Lean-first (no Rocq counterpart).

`tokenSimple` (etcd's default provider) keeps a map `simpleTokens` from token to user name under
`simpleTokensMu`, and a TTL keeper (`simpleTokenTTLKeeper`, while auth is enabled) whose goroutine
deletes expired tokens. The binding (`tokenProviderOk`'s `info` clause): every token in the map was
issued to its user. The lock invariant (`simpleLk`) holds, for every entry `t ↦ u` of the map, the
persistent binding `t ↦ u` in both the externally visible map (`γt`) and the provider's local
map (`γf`). The caller of `assign` holds an exclusive right to issue that token to its user
(`authnCtx`). This excludes a second issuance and rules out the panic in `assignSimpleTokenToUser`.

**Two hypotheses, not axioms** (`tokenSimple_okA`'s premises): the keeper's `run` (a `time.Ticker`,
`Time.After`) and `stop` (the channel protocol between them) are assumed to return given the
keeper's resources (`keeperOk`: its read-only fields, the provider's mutex with its invariant, the
delete callback's spec, the two channels in invariants), which the proof of `enable` produces
(`TokenKeeperRun.lean` discharges them). `isValidSimpleToken` is proved (`tokenSimple.isValidSimpleToken.wp_proof`):
on a context whose `Done()` returns nil or a channel a receive may complete on
(`auth.ctxDoneRecv`, the contract's `info` premise since auth-schema-fix S1, 2026-11-12). (Until
then it was a hypothesis over every context, `ValidSpec`, which is false: a nil context panics at the `select`'s
`ctx.Done()`, `notes/auth-validspec-false.md`.)

**The mode**: the provider is created with the names of the token bindings and its local map
(`γt`, `γf`), before the store's history exists; it meets the contract in the mode `on γa` for the
history allocated with those names (`authHist_alloc`). In `off` and `any` the contract's `assign`
premise carries no right to issue the token, which the panic's refutation needs.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.auth.InvAuth
public import Perennial.Golang.Theory.Chan.AuSpec.ChanAuNew
public import Spec.go_uber_org.zap.Logger__Debug
public import Spec.go_uber_org.zap.String
public import Perennial.Proof.strconv.Link
public import Perennial.Proof.context
public import Perennial.Proof.fmt.Link
public import Proof.fmt.SprintfPure

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.auth auth

namespace auth

/-- **Every user in the token map has a name of at most `userNameMax` bytes** (landing B1 of #91, 2026-12-23): a token is
issued only to a stored user; what `info` says of the auth info it returns. -/
def tokNamesOk (m : GMap GoString GoString) : Prop :=
  ∀ t u : GoString, m !! t = some u → u.length ≤ userNameMax

theorem tokNamesOk_empty : tokNamesOk ∅ := by
  intro t u h; simp at h

theorem tokNamesOk_insert {m : GMap GoString GoString} (h : tokNamesOk m) (t u : GoString) (hu : u.length ≤ userNameMax) :
    tokNamesOk (<[t := u]> m) := by
  intro t' u' h'
  rcases (GMap.lookup_insert_Some m t t' u u').1 h' with ⟨_, rfl⟩ | ⟨_, h'⟩
  · exact hu
  · exact h t' u' h'

theorem tokNamesOk_delete {m : GMap GoString GoString} (h : tokNamesOk m) (t : GoString) : tokNamesOk (GMap.delete t m) := by
  intro t' u' h'
  exact h t' u' ((GMap.lookup_delete_Some m t t' u').1 h').2

section defs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- `&t.<f>` (a `*tokenSimple`) -/
abbrev tsF (f : GoString) (p : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.auth.tokenSimple f p

/-- `&tm.<f>` (a `*simpleTokenTTLKeeper`) -/
abbrev kpF (f : GoString) (k : Loc) : Loc :=
  structFieldRef go_etcd_io.etcd.server.v3.auth.simpleTokenTTLKeeper f k

end defs

section pred
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A keeper's map (`tm.tokens`, its expiry times) and its TTL, read under the provider's mutex:
the lock invariant holds them for every keeper the provider created (an old keeper's goroutine may
still take the lock after `disable()` replaced it). -/
def keeperMap (k : Loc) : IProp GF :=
  iprop(∃ (km : Loc) (tm : GMap GoString time.Time) (ttl : time.Duration),
    kpF go!"tokens" k ↦□ km ∗ km ↦$ tm ∗ kpF go!"simpleTokenTTL" k ↦□ ttl)

/-- The provider's mutex guards the physical token map, the authority for the local map
`γf`, and persistent elements of both `γt` and `γf` for each entry. It also guards half
the keeper field (the admin side reads the other half outside the lock), the keeper
maps indexed by the ghost set `γk`, the positive TTL, and the bound on the users' names (`tokNamesOk`). -/
def simpleLk (p : Loc) (γt γf γk : GName) : IProp GF :=
  iprop(∃ (mp : Loc) (m : GMap GoString GoString) (k : Loc) (K : GMap Loc Unit) (ttl : time.Duration)
      (S : GMap GoString GoString),
    tsF go!"simpleTokens" p ↦ mp ∗ mp ↦$ m ∗
    ([∗map] t ↦ u ∈ m, ghostMapElem γt t DFrac.discard u ∗ ghostMapElem γf t DFrac.discard u) ∗
    tokAuth γt γf S ∗
    tsF go!"simpleTokenKeeper" p ↦{DFrac.own (1 : Qp).half} k ∗ ⌜k = null ∨ K.lookup k = some ()⌝ ∗
    ghostMapAuth γk 1 K ∗ ([∗map] k' ↦ _u ∈ K, keeperMap k' ∗ ghostMapElem γk k' DFrac.discard ()) ∗
    tsF go!"simpleTokenTTL" p ↦ ttl ∗ ⌜0 < sint.Z ttl⌝ ∗ ⌜tokNamesOk m⌝)

/-- The provider's read-only fields and its mutex (persistent). -/
def simpleOk (p : Loc) (γt γf : GName) : IProp GF :=
  iprop(∃ (lg : Loc) (γk : GName), tsF go!"lg" p ↦□ lg ∗ zapLoggerOk lg ∗
    (∃ γm, sync.isMutex γm (tsF go!"simpleTokensMu" p) (simpleLk p γt γf γk)))

instance simpleOk_persistent (p : Loc) (γt γf : GName) :
    Persistent (simpleOk (GF := GF) p γt γf) := by
  unfold simpleOk; infer_instance

end pred

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- A keeper of the set, its map out and back. -/
theorem keepers_acc (γk : GName) (K : GMap Loc Unit) (k : Loc) (hk : K.lookup k = some ()) :
    ([∗map] k' ↦ _u ∈ K, iprop(keeperMap (GF := GF) k' ∗ ghostMapElem γk k' DFrac.discard ())) ⊢
      keeperMap k ∗
        (keeperMap k -∗ [∗map] k' ↦ _u ∈ K, iprop(keeperMap k' ∗ ghostMapElem γk k' DFrac.discard ())) := by
  iintro H
  icases (BigSepM.bigSepM_lookup_acc
    (Φ := fun k' (_ : Unit) => iprop(keeperMap (GF := GF) k' ∗ ghostMapElem γk k' DFrac.discard ())) hk).1 $$ H
    with ⟨⟨Hkm, #He⟩, Hback⟩
  iframe Hkm
  iintro Hkm
  iapply Hback
  iframe Hkm He

/-- The issued element of a token the map holds (persistent), with its shape, the map's and the
authority's resources kept. -/
theorem big_issued (γt γf : GName) (S : GMap GoString GoString) (m : GMap GoString GoString)
    (t : GoString) :
    ([∗map] t ↦ u ∈ m, iprop(ghostMapElem (GF := GF) γt t DFrac.discard u ∗
        ghostMapElem γf t DFrac.discard u)) ∗ tokAuth γt γf S ⊢
      ([∗map] t ↦ u ∈ m, iprop(ghostMapElem (GF := GF) γt t DFrac.discard u ∗
        ghostMapElem γf t DFrac.discard u)) ∗ tokAuth γt γf S ∗
      □ (∀ u : GoString, ⌜m !! t = some u⌝ → ghostMapElem γt t DFrac.discard u ∗ ⌜tokShape t⌝) := by
  cases h : m !! t with
  | none =>
    iintro ⟨H, Ha⟩; iframe H Ha
    iintro !> %u %hu
    exact absurd hu (by simp)
  | some u0 =>
    iintro ⟨H, Ha⟩
    icases (BigSepM.bigSepM_lookup_acc h).1 $$ H with ⟨⟨#Hi, #Hf⟩, Hback⟩
    ihave H := Hback $$ [Hf]
    · iframe Hf Hi
    icases tokAuth_lookup γt γf S t u0 $$ [$Ha $Hf] with ⟨Ha, %Hsh⟩
    iframe H Ha
    iintro !> %u %hu
    simp only [Option.some.injEq] at hu
    subst hu; iframe Hi; ipureintro; exact Hsh

/-- A token whose right to issue is held is not in the map. -/
theorem big_fresh_none (γt γf : GName) (m : GMap GoString GoString) (t user : GoString) :
    ([∗map] t ↦ u ∈ m, iprop(ghostMapElem (GF := GF) γt t DFrac.discard u ∗
        ghostMapElem γf t DFrac.discard u)) ∗ ghostMapElem γt t (DFrac.own 1) user ⊢
      ([∗map] t ↦ u ∈ m, iprop(ghostMapElem (GF := GF) γt t DFrac.discard u ∗
        ghostMapElem γf t DFrac.discard u)) ∗ ghostMapElem γt t (DFrac.own 1) user ∗
      ⌜m !! t = none⌝ := by
  cases h : m !! t with
  | none =>
    iintro ⟨H, Hf⟩; iframe H Hf; ipureintro; trivial
  | some u0 =>
    iintro ⟨H, Hf⟩
    icases (BigSepM.bigSepM_lookup_acc h).1 $$ H with ⟨⟨#Hsp, -⟩, -⟩
    ihave %Hne := tokSpent_ne γt t t u0 user $$ [$Hsp $Hf]
    exact absurd rfl Hne

/-- `tm.resetSimpleToken(token)`: the keeper's map, kept. -/
theorem simpleTokenTTLKeeper.resetSimpleToken.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (k : Loc) (token : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ keeperMap (GF := GF) k }}
      (App (Val #(methods (go.GoType.PointerType simpleTokenTTLKeeper.ty) go!"resetSimpleToken" #k))
        (Val #token))
    {{ RET #(); keeperMap k }} := by
  wp_start as Hk
  imod machineClockLb_min with #Hmclk
  iunfold keeperMap at Hk
  icases Hk with ⟨%km, %tm, %ttl, #Hkm, Htm, #Httl⟩
  (try wp_auto)
  wp_apply (wp_map_lookup2 go.string time.Time.ty km tm token) $$ [$Htm] as Htm
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    wp_apply (time.wp_Now _) $$ [$Hmclk] as %now -
    wp_apply time.Time.wp_Add as %t' -
    (try wp_auto)
    wp_apply (wp_mapInsert go.string km tm token t') $$ [$Htm] as Htm
    (try wp_auto)
    iapply HΦ
    iunfold keeperMap; iexists km, _, ttl; iframe #; iexact Htm
  (try wp_auto)
  iapply HΦ
  iunfold keeperMap; iexists km, tm, ttl; iframe #; iexact Htm

/-- `tm.addSimpleToken(token)`: the keeper's map, kept. -/
theorem simpleTokenTTLKeeper.addSimpleToken.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (k : Loc) (token : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ keeperMap (GF := GF) k }}
      (App (Val #(methods (go.GoType.PointerType simpleTokenTTLKeeper.ty) go!"addSimpleToken" #k))
        (Val #token))
    {{ RET #(); keeperMap k }} := by
  wp_start as Hk
  imod machineClockLb_min with #Hmclk
  iunfold keeperMap at Hk
  icases Hk with ⟨%km, %tm, %ttl, #Hkm, Htm, #Httl⟩
  (try wp_auto)
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %now -
  wp_apply time.Time.wp_Add as %t' -
  (try wp_auto)
  wp_apply (wp_mapInsert go.string km tm token t') $$ [$Htm] as Htm
  (try wp_auto)
  iapply HΦ
  iunfold keeperMap; iexists km, _, ttl; iframe #; iexact Htm

/-- **The provider's index waiter** (`indexWaiter`, a `func(uint64) <-chan struct{}` set by
`newTokenProviderSimple`) at the readiness cell `γy`: read-only, and for every index, once the cell
is shot (`tpShot γy`: the server's waiter reads `s.applyWait`, which `start` sets; auth-schema-fix
S1 option A, 2026-11-12; in the mode `on γa` the cell is `γa.rdy`, and `tpReady (.on γa)` is its
shot), it returns a channel `anyRecv`. -/
def simpleWaitOk (p : Loc) (γy : GName) : IProp GF :=
  iprop(∃ iw : GoFunc, tsF go!"indexWaiter" p ↦□ iw ∗
    □ (∀ idx : w64, {{ tpShot γy }} (App (Val #iw) (Val #idx)) {{ (ch : Loc), RET #ch; anyRecv ch }}))

instance simpleWaitOk_persistent (p : Loc) (γy : GName) :
    Persistent (simpleWaitOk (GF := GF) p γy) := by
  unfold simpleWaitOk; infer_instance

/-- **`info`**: a token the map holds was issued to the user it maps to. -/
theorem tokenSimple.info.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (P : IProp GF) [Persistent P] (p : Loc) (γt γf : GName)
    (γa : AuthNames) (hγt : γa.tok = γt) (ctx : GoInterface) (token : GoString) (rev : w64)
    (hValid : {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ P }}
      (App (App (Val (p @!! go.GoType.PointerType tokenSimple.ty @!! go!"isValidSimpleToken"))
        (Val #ctx)) (Val #token))
      {{ (b : Bool), RET #b; True }})
    (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ simpleOk p γt γf ∗ P ∗
      ▷ (∀ (a : Loc) (ok : Bool), authInfoRO a ∗
        (if ok then infoBound (.on γa) token a else iprop(True)) -∗ Φ (PairV #a #ok)) ⊢
      WP (App (App (App (Val #(methods (go.GoType.PointerType tokenSimple.ty) go!"info" #p))
        (Val #ctx)) (Val #token)) (Val #rev)) {{ Φ }} := by
  iintro ⟨#Hpkg, #Hok, #HP, HΦ⟩
  wp_method_call; wp_call
  iapply wp_fupd
  (try wp_auto)
  wp_apply hValid $$ [] as %b -
  · iframe #
  (try wp_auto)
  cases b
  · (try wp_auto)
    imodintro
    iapply HΦ
    isplitr
    · iunfold authInfoRO; ileft; ipureintro; rfl
    simp only [Bool.false_eq_true, ite_false]
    itrivial
  (try wp_auto)
  iunfold simpleOk at Hok
  icases Hok with ⟨%lg, %γk, #Hlg, #Hlgnn, #Hmu⟩
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HI⟩
  iunfold simpleLk at HI
  icases HI with ⟨%mp, %m, %k, %ks, %ttl, %S, Hmp, Hm, Hbig, Hauth, Hk, %Hkks, HKa, Hks, Httl, %Httlpos, %Hnames⟩
  (try wp_auto)
  wp_apply (wp_map_lookup2 go.string go.string mp m token) $$ [$Hm] as Hm
  (try wp_auto)
  -- the keeper's reset, when the token is in the map and the keeper is set
  wp_join iprop(t_ptr ↦ p ∗ token_ptr ↦ token ∗ tsF go!"simpleTokenKeeper" p ↦{DFrac.own (1 : Qp).half} k ∗
      ([∗map] k' ↦ _u ∈ ks, iprop(keeperMap k' ∗ ghostMapElem γk k' DFrac.discard ())))
    with [t token Hk Hks] as ⟨t, token, Hk, Hks⟩
  · (try wp_auto)
    wp_if_destruct
    · (try wp_auto); iframe t token Hk Hks
    (try wp_auto)
    rcases Hkks with Hkn | Hkm
    · exact absurd Hkn Hif
    icases keepers_acc γk ks k Hkm $$ Hks with ⟨Hkp, Hback⟩
    wp_apply (simpleTokenTTLKeeper.resetSimpleToken.wp_proof k token) $$ [Hkp] as Hkp
    · iframe Hkp
    (try wp_auto)
    ihave Hks := Hback $$ Hkp
    iframe t token Hk Hks
    ipureintro; rfl
  icases big_issued γt γf S m token $$ [$Hbig $Hauth] with ⟨Hbig, Hauth, #Hiss⟩
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk Hmp Hm Hbig Hauth Hk HKa Hks Httl]
  · iunfold simpleLk
    iexists mp, m, k, ks, ttl, S
    iframe Hmp Hm Hbig Hauth Hk HKa Hks Httl
    ipureintro; exact ⟨Hkks, Httlpos, Hnames⟩
  (try wp_auto)
  irename «$r0» => Ha
  generalize «$r0_ptr» = a at *
  ihave %Hann := typedPointsto_not_null _ _ _ $$ Ha
  ihave Haf := typedPointsto_split _ _ _ $$ Ha
  simp only [TypedPointsto.typedPointstoDef]
  iNamed Haf
  ipersist Username
  ipersist Revision
  imodintro
  iapply HΦ
  isplitr
  · iunfold authInfoRO; iright
    iexists ((m !! token).getD (zero_val GoString)), rev; isplitr
    · ipureintro; exact Hann
    isplitr
    · ipureintro
      cases hlk : m !! token with
      | none => exact Nat.zero_le _
      | some u => exact Hnames token u hlk
    iframe Username Revision
  cases hlk : m !! token with
  | none => simp only [Option.isSome_none, Bool.false_eq_true, decide_false, ite_false]; itrivial
  | some u =>
    simp only [Option.isSome_some, decide_true, ite_true]
    iunfold infoBound; isplitr
    · ipureintro; exact Hann
    iexists u; simp only [hlk, Option.getD_some]
    iframe Username
    unfold tokOk tokIssued
    simp only [hγt]
    iapply Hiss $$ %u
    ipureintro; rfl

/-- **`assignSimpleTokenToUser`**, with the right to issue `tok`: `tok` issued to `user`. -/
theorem tokenSimple.assignSimpleTokenToUser.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p : Loc) (γt γf : GName) (γa : AuthNames) (hγt : γa.tok = γt)
    (hγf : γa.fresh = γf) (user tok : GoString) (hsh : tokShape tok) (hu : user.length ≤ userNameMax) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ simpleOk p γt γf ∗
        tokFresh γa tok user }}
      (App (App (Val #(methods (go.GoType.PointerType tokenSimple.ty) go!"assignSimpleTokenToUser" #p))
        (Val #user)) (Val #tok))
    {{ RET #(); tokIssued γa tok user }} := by
  subst hγt hγf
  wp_start as ⟨#Hok, Hfr⟩
  iunfold simpleOk at Hok
  icases Hok with ⟨%lg, %γk, #Hlg, #Hlgnn, #Hmu⟩
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlk, HI⟩
  iunfold simpleLk at HI
  icases HI with ⟨%mp, %m, %k, %ks, %ttl, %S, Hmp, Hm, Hbig, Hauth, Hk, %Hkks, HKa, Hks, Httl, %Httlpos, %Hnames⟩
  -- the token is not in the map (its right is held), then issued (whichever branch is taken)
  icases big_fresh_none γa.tok γa.fresh m tok user $$ [Hbig Hfr] with ⟨Hbig, Hfr, %Hnone⟩
  · iframe Hbig; iunfold tokFresh at Hfr; iexact Hfr
  imod tokIssue γa S tok user hsh $$ [$Hauth Hfr] with ⟨%S', Hauth, #Hiss, #Hsp⟩
  · iunfold tokFresh; iexact Hfr
  (try wp_auto)
  wp_if_destruct
  · -- no keeper (auth disabled): the token is not stored
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk Hmp Hm Hbig Hauth Hk HKa Hks Httl]
    · iunfold simpleLk
      iexists mp, m, null, ks, ttl, S'
      iframe Hmp Hm Hbig Hauth Hk HKa Hks Httl
      ipureintro; exact ⟨Or.inl rfl, Httlpos, Hnames⟩
    (try wp_auto)
    iapply HΦ
    iexact Hiss
  (try wp_auto)
  wp_apply (wp_map_lookup2 go.string go.string mp m tok) $$ [$Hm] as Hm
  (try wp_auto)
  cases hlk : m !! tok with
  | some u =>
    rw [Hnone] at hlk; cases hlk
  | none =>
  (try wp_auto)
  wp_apply (wp_mapInsert go.string mp m tok user) $$ [$Hm] as Hm
  (try wp_auto)
  rcases Hkks with Hkn | Hkm
  · exact absurd Hkn Hif
  icases keepers_acc γk ks k Hkm $$ Hks with ⟨Hkp, Hback⟩
  wp_apply (simpleTokenTTLKeeper.addSimpleToken.wp_proof k tok) $$ [$Hkp] as Hkp
  ihave Hks := Hback $$ Hkp
  (try wp_auto)
  ihave Hbig : [∗map] t ↦ u ∈ (<[tok := user]> m),
      iprop(ghostMapElem (GF := GF) γa.tok t DFrac.discard u ∗ ghostMapElem γa.fresh t DFrac.discard u) $$
      [Hbig]
  · iapply (BigSepM.bigSepM_insert hlk).2
    iframe Hbig Hsp
    iunfold tokIssued at Hiss
    icases Hiss with ⟨Hi, -⟩
    iexact Hi
  wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlk Hmp Hm Hbig Hauth Hk HKa Hks Httl]
  · iunfold simpleLk
    iexists mp, _, k, ks, ttl, S'
    iframe Hmp Hm Hbig Hauth Hk HKa Hks Httl
    ipureintro; exact ⟨Or.inr Hkm, Httlpos, tokNamesOk_insert Hnames tok user hu⟩
  (try wp_auto)
  iapply HΦ
  iexact Hiss

/-- The two keys consumed by simple-token assignment, for an ordinary
Authenticate entry or an internal root context. -/
def assignValues (ci : GoInterfaceOk) (idx : w64) (pre : GoString) : IProp GF :=
  iprop(
    □ (∀ x : AuthenticateParamIndex,
      {{ True }} (App (Val #(methods ci.ty go!"Value" ci.v))
        (Val #(interface.mkOk AuthenticateParamIndex.ty #x)))
      {{ (v : GoInterface), RET #v; ⌜v = interface.mkOk go.uint64 #idx⌝ }}) ∗
    □ (∀ x : AuthenticateParamSimpleTokenPrefix,
      {{ True }} (App (Val #(methods ci.ty go!"Value" ci.v))
        (Val #(interface.mkOk AuthenticateParamSimpleTokenPrefix.ty #x)))
      {{ (v : GoInterface), RET #v; ⌜v = interface.mkOk go.string #pre⌝ }}))

/-- The simple provider uses the two supplied keys exactly. The authority for
the resulting token must already have been issued to this caller. -/
theorem tokenSimple.assign.wp_proofAt [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (p : Loc) (γa : AuthNames) (ci : GoInterfaceOk) (user : GoString) (rev idx : w64)
    (pre : GoString) (Hpre : tokPrefixOk pre) (hu : user.length ≤ userNameMax) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
        simpleOk p γa.tok γa.fresh ∗ assignValues ci idx pre ∗
        tokFresh γa (simpleTok pre idx) user }}
      (App (App (App (Val #(methods (go.GoType.PointerType tokenSimple.ty) go!"assign" #p))
        (Val #(GoInterface.ok ci))) (Val #user)) (Val #rev))
    {{ RET (PairV #(simpleTok pre idx) #(GoInterface.nil)); tokIssued γa (simpleTok pre idx) user }} := by
  wp_start as ⟨#Hok, Hctx, Hfr⟩
  iunfold assignValues at Hctx
  icases Hctx with ⟨#HVi, #HVp⟩
  (try wp_auto)
  wp_apply HVi as %v1 %Hv1
  subst Hv1
  (try wp_auto)
  wp_apply HVp as %v2 %Hv2
  subst Hv2
  (try wp_auto)
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %asl ⟨Hasl, -⟩
  (try wp_auto)
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  have hl : [interface.mkOk go.string #pre, GoInterface.nil].set (sint.nat (W64 (0 + 1)))
      (interface.mkOk go.uint64 #idx) = [interface.mkOk go.string #pre, interface.mkOk go.uint64 #idx] := by
    rfl
  rw [hl]
  wp_apply (fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%s.%d"
      [.dir none fmt.verb_s, .lit go!".", .dir none fmt.verb_d] _ _ _ _ (by fmt_encode) (by fmt_fits)
      (.str _ _ _ (.int _ _ _ _ (.uint64 idx) .nil))) $$ [$Hasl] as %tok ⟨-, %Htok⟩
  have htok : tok = simpleTok pre idx := by
    simp (config := { decide := true }) [Htok, simpleTok, fmt.render, fmt.dirOutFn, fmt.decimalPad_zero]
  subst htok
  (try wp_auto)
  wp_apply (tokenSimple.assignSimpleTokenToUser.wp_proof p γa.tok γa.fresh γa rfl rfl user (simpleTok pre idx) ⟨pre, idx, rfl, Hpre⟩ hu)
    $$ [Hfr] as #Hiss
  · iframe #; iexact Hfr
  (try wp_auto)
  iapply HΦ; iexact Hiss

/-- **`assign`**, on an `Authenticate` context: a token issued to the user, or an error. -/
theorem tokenSimple_assign [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p : Loc) (γt γf : GName) (γa : AuthNames) (hγt : γa.tok = γt)
    (hγf : γa.fresh = γf) (ctx : GoInterface) (user : GoString) (rev : w64) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ simpleOk p γt γf ∗
        authnCtx (.on γa) ctx user ∗ ⌜user.length ≤ userNameMax⌝ }}
      (App (App (App (Val #(methods (go.GoType.PointerType tokenSimple.ty) go!"assign" #p))
        (Val #ctx)) (Val #user)) (Val #rev))
    {{ (t : GoString) (err : GoInterface), RET (PairV #t #err);
        (⌜err = GoInterface.nil⌝ ∗ tokOk (.on γa) t user ∗ ⌜tokIdxPos t⌝) ∨
            (⌜err ≠ GoInterface.nil⌝ ∗ ∃ e : AuthErr, ⌜e ≠ .authNotEnabled ∧ e ≠ .permissionDenied ∧ e ≠ .userEmpty⌝ ∗ authErrOf e err) }} := by
  subst hγt hγf
  iintro %Φ ⟨#Hpkg, #Hok, Hctx, %hu⟩ HΦ
  iunfold authnCtx at Hctx
  icases Hctx with ⟨%ci, %idx, %pre, %Hci, #HVi, #HVp, Hfr, %Hpre, %Hidx⟩
  subst Hci
  iapply tokenSimple.assign.wp_proofAt p γa ci user rev idx pre Hpre hu $$ [Hfr] [HΦ]
  · iframe Hpkg Hok
    isplitl []
    · iunfold assignValues; iframe HVi HVp
    iunfold freshOk at Hfr; iexact Hfr
  inext; iintro #Hiss
  iapply HΦ
  ileft
  isplitr
  · ipureintro; rfl
  isplitl []
  · iunfold tokOk; iexact Hiss
  ipureintro; exact ⟨pre, idx, rfl, Hpre, Hidx⟩

end proof

section proof_lc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.auth.Assumptions]

/-- **`isValidSimpleToken`** (the auth plan's S5c, 2026-10-25), on a context whose `Done()` returns
nil or a channel a receive may complete on (`auth.ctxDoneRecv`; auth-schema-fix S1, 2026-11-12:
until then on Perennial's `context.isContext`) and with the provider's index waiter: it returns
(`strings.Split`, `strconv.ParseUint`, then a `select` on the waiter's channel and the context's
`Done`, a nil one never ready: `chan.wp_select_blocking_nil`). -/
theorem tokenSimple.isValidSimpleToken.wp_proof (p : Loc) (γy : GName) (ci : GoInterfaceOk) (token : GoString) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ simpleWaitOk p γy ∗
        tpShot γy ∗ auth.ctxDoneRecv ci }}
      (App (App (Val (p @!! go.GoType.PointerType tokenSimple.ty @!! go!"isValidSimpleToken"))
        (Val #(GoInterface.ok ci))) (Val #token))
    {{ (b : Bool), RET #b; True }} := by
  wp_start as ⟨#Hw, #Hrdy, #Hctx⟩
  (try wp_auto)
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  wp_apply strings.wp_Split token go!"." (by decide) $$ [$Hstr] as %sl ⟨Hsl, -⟩
  ihave %Hslen := ownSlice_len $$ Hsl
  (try wp_auto)
  iunfold auth.ctxDoneRecv at Hctx
  iunfold simpleWaitOk at Hw
  icases Hw with ⟨%iw, #Hiw, #Hiws⟩
  wp_if_destruct
  · -- two fields: the second parsed as the index
    have hb : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) < sint.Z sl.len := by
      rw [Hif]; constructor <;> decide
    obtain ⟨s0, s1, hsp⟩ : ∃ s0 s1, strings.split token [46#8] = [s0, s1] := by
      have h2 : (strings.split token [46#8]).length = 2 := by rw [Hslen.1, Hif]; rfl
      match hx : strings.split token [46#8], h2 with
      | [a, b], _ => exact ⟨a, b, rfl⟩
    rw [ite_eq_left hb]
    wp_apply wp_load_slice_index sl (sint.Z (W64 1)) _ _ s1 hb.1 $$ [$Hsl] as Hsl
    · ipureintro; rw [hsp]; rfl
    (try wp_auto)
    ihave #Hsc : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
    · iPkgInit
    wp_apply (_root_.Perennial.strconv.wp_ParseUint s1 (W64 10) (W64 0) (by decide) (by decide) (by decide)
      (by decide)) $$ [$Hsc] as %x %err Hres
    cases hp : internal.strconv.parseUint s1 10 0 <;>
      simp only [hp]
    · icases Hres with %Hok
      obtain ⟨rfl, rfl⟩ := Hok
      (try wp_auto)
      wp_apply Hiws $$ [] as %ch0 #Hch0
      · iexact Hrdy
      (try wp_auto)
      wp_apply +noauto Hctx as %ch1 #Hch1
      (try wp_auto)
      iunfold auth.anyRecv at Hch0
      icases Hch0 with ⟨%γ0, #Hic0, #Hau0⟩
      wp_apply_core chan.wp_select_blocking_nil
      iapply BigAndL.bigAndL_cons.2
      isplit
      · ileft
        simp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch0, γ0
        isplit
        · ipureintro; rfl
        isplit
        · iexact Hic0
        iapply Hau0
        iintro %v %ok
        (try wp_auto)
        iapply HΦ; itrivial
      iapply BigAndL.bigAndL_cons.2
      isplit
      · icases Hch1 with (%Hnil | Hch1)
        · iright
          iapply (chan.nilClausePre_recv Unit ch1 _ Hnil)
        iunfold auth.anyRecv at Hch1
        icases Hch1 with ⟨%γ1, #Hic1, #Hau1⟩
        ileft
        simp only [chan.blockingClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch1, γ1
        isplit
        · ipureintro; rfl
        isplit
        · iexact Hic1
        iapply Hau1
        iintro %v %ok
        (try wp_auto)
        iapply HΦ; itrivial
      iapply BigAndL.bigAndL_nil.2
      itrivial
    all_goals
      iunfold strconv.numErrorOf at Hres
      icases Hres with ⟨-, %l, %e, %Herr, -⟩
      subst Herr
      (try wp_auto)
      iapply HΦ; itrivial
  · (try wp_auto); iapply HΦ; itrivial

/-- **`info` on a context** (the auth plan's S5c; over `auth.ctxDoneRecv` since auth-schema-fix S1):
a token the map holds was issued to the user it maps to (`tokenSimple.isValidSimpleToken.wp_proof`). -/
theorem tokenSimple_info_ctx [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (p : Loc) (γt γf : GName) (γa : AuthNames) (hγt : γa.tok = γt)
    (ci : GoInterfaceOk) (token : GoString) (rev : w64)
    (Φ : val → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗ simpleOk p γt γf ∗
      simpleWaitOk p γa.rdy ∗ tpReady (.on γa) ∗ auth.ctxDoneRecv ci ∗
      ▷ (∀ (a : Loc) (ok : Bool), authInfoRO a ∗
        (if ok then infoBound (.on γa) token a else iprop(True)) -∗ Φ (PairV #a #ok)) ⊢
      WP (App (App (App (Val #(methods (go.GoType.PointerType tokenSimple.ty) go!"info" #p))
        (Val #(GoInterface.ok ci))) (Val #token)) (Val #rev)) {{ Φ }} := by
  iintro ⟨#Hpkg, #Hok, #Hw, #Hrdy, #Hctx, HΦ⟩
  iapply tokenSimple.info.wp_proof iprop(simpleWaitOk p γa.rdy ∗ tpReady (.on γa) ∗ auth.ctxDoneRecv ci)
    p γt γf γa hγt (GoInterface.ok ci) token rev
  · iintro %Ψ ⟨#Hpkg', #Hw', #Hrdy', #Hctx'⟩ HΨ
    iunfold tpReady at Hrdy'
    iapply (tokenSimple.isValidSimpleToken.wp_proof p γa.rdy ci token) $$ [] HΨ
    iframe #
  iframe #; iexact HΦ

end proof_lc

end auth

end EtcdGrove
end Perennial
