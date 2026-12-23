/- RWMutex over a direct client's KV and point watch.
The operations below specialize the recipe method proofs to the leased create
transaction, predecessor read and ordinary delete. The original rwHeldAt and
rwUnlockResult predicates still express acquisition and release. -/
module
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.NewKVQueue
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueWatchClient
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.RecipeError
public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.Link

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.recipes

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.experimental.recipes go_etcd_io.etcd.api.v3
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [EM : EtcdModel GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.client.v3.experimental.recipes.Assumptions]


open Perennial.EtcdGrove.concurrency

/- A held key only needs a single-key delete on release. -/
def rwDeleteKV (kv : GoInterface) (pfx : GoString) : IProp GF :=
  match kv with
  | .nil => iprop(True)
  | .ok k => isEtcdDeleteKVTodo k pfx

instance rwDeleteKV_persistent (kv : GoInterface) (pfx : GoString) :
    Persistent (rwDeleteKV (GF := GF) kv pfx) := by
  cases kv <;> unfold rwDeleteKV <;> infer_instance

/- The mutex calls the leased create transaction, a predecessor read,
a watch and an ordinary delete. -/
def rwClient (cl : Loc) (pfx : GoString) (lease : w64) : IProp GF :=
  iprop((∃ kv : GoInterfaceOk, clientKVAddr cl ↦□ GoInterface.ok kv ∗ queueTxn kv pfx lease ∗
            isEtcdKVTodo kv pfx ∗ isEtcdDeleteKVTodo kv pfx) ∗
      queueWatchClient cl pfx)

instance rwClient_persistent (cl : Loc) (pfx : GoString) (lease : w64) :
    Persistent (rwClient (GF := GF) cl pfx lease) := by
  unfold rwClient; infer_instance

def isRWNet (m s : Loc) (γ : SessionNames) (client : Loc) (id : w64) (pfx : GoString) :
    IProp GF :=
  iprop(structFieldRef RWMutex go!"s" m ↦□ s ∗
    structFieldRef RWMutex go!"ctx" m ↦□ GoInterface.ok todoCtxVal ∗
    structFieldRef RWMutex go!"pfx" m ↦□ pfx ∗ ⌜pfx ≠ [] ∧ pfx.length ≤ 2 ^ 27 + 1⌝ ∗
    isSession s γ client id ∗ rwClient client pfx id ∗ context.isClosedchanInit)

instance isRWNet_persistent (m s : Loc) (γ : SessionNames) (client : Loc) (id : w64)
    (pfx : GoString) : Persistent (isRWNet (GF := GF) m s γ client id pfx) := by
  unfold isRWNet; infer_instance

/-- Exclusive ownership of myKey. A tracked key carries the permission
to delete through its embedded client. The initial state tracks only the field. -/
def rwNetKey (m : Loc) (pfx : GoString) : Option (Loc × RemoteKVSt) → IProp GF
  | none => iprop(∃ ek : Loc, structFieldRef RWMutex go!"myKey" m ↦ ek)
  | some (ek, st) => iprop(structFieldRef RWMutex go!"myKey" m ↦ ek ∗ ownEphemeralKV ek st ∗
      rwDeleteKV st.kv pfx ∗ ⌜pfx <+: st.key⌝)

/- The field `myKey` of any key state (dropping the key's ownership). -/
omit package_sem in
theorem rwNetKey_field (m : Loc) (pfx : GoString) (o : Option (Loc × RemoteKVSt)) :
    rwNetKey (GF := GF) m pfx o ⊢ ∃ ek : Loc, structFieldRef RWMutex go!"myKey" m ↦ ek := by
  rcases o with _ | ⟨ek, st⟩
  · unfold rwNetKey; iintro H; iexact H
  · unfold rwNetKey; iintro ⟨H, -⟩; iexists ek; iexact H

/- The key a successful `newUniqueEphemeralKey(s, kp)` returns, with the client's `KV`, as
`myKey`'s state. -/
omit package_sem in
theorem rwNetKey_new (m client : Loc) (id : w64) (pfx kp key : GoString) (kv : GoInterfaceOk) (ek : Loc)
    (r : w64) (hp : pfx <+: kp) (hk : kp ++ go!"/" <+: key) :
    structFieldRef RWMutex go!"myKey" m ↦ ek ∗ ownEphemeralKV (GF := GF) ek ⟨GoInterface.ok kv, key, r, []⟩ ∗
      clientKVAddr client ↦□ GoInterface.ok kv ∗ rwClient client pfx id ⊢
      rwNetKey m pfx (some (ek, ⟨GoInterface.ok kv, key, r, []⟩)) := by
  iintro ⟨Hmk, Hek, #HKVf, #Hcl⟩
  iunfold rwClient at Hcl
  icases Hcl with ⟨⟨%kv', #HKVf', -, -, #Hkvc⟩, -⟩
  icombine HKVf HKVf' gives %Heq
  cases Heq
  simp only [rwNetKey, rwDeleteKV]
  iframe Hmk Hek Hkvc
  ipureintro
  exact hp.trans ((List.prefix_append _ _).trans hk)

/-- Successful acquisitions record creation with the session lease and
the revision since which the key holds the chosen role. A failed wait may
already have replaced myKey, so an error leaves its state existential. -/
def rwNetResult (m : Loc) (pfx : GoString) (id : w64) (role : RWRole) (lo : w64)
    (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ (ek : Loc) (st : RemoteKVSt) (R : w64),
      rwNetKey m pfx (some (ek, st)) ∗ keyCreatedAt pfx st.key [] id st.rev ∗ etcdReached R ∗
      rwHeldAt pfx role st.key st.rev R ∗
      ⌜sint.Z lo ≤ sint.Z st.rev ∧ st.kv ≠ GoInterface.nil⌝) ∨
    (⌜err ≠ GoInterface.nil⌝ ∗ ∃ o : Option (Loc × RemoteKVSt), rwNetKey m pfx o))

abbrev newEphemeralKV.specRW : Prop :=
  ∀ (s : Loc) (γ : concurrency.SessionNames) (client : Loc) (id : w64) (pfx key val : GoString)
    (lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗ levelTok 0 ∗ (concurrency.isSession s γ client id ∗ rwClient client pfx id ∗
      etcdReached lo ∗ ⌜pfx <+: key ∧ key.length ≤ recipesStrMax ∧ val.length ≤ recipesStrMax⌝) }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.newEphemeralKV))
      (Val #s)) (Val #key)) (Val #val))
  {{ (ek : Loc) (err : GoInterface), RET (PairV #ek #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (kv : GoInterfaceOk) (r : w64),
        clientKVAddr client ↦□ GoInterface.ok kv ∗
        ownEphemeralKV ek ⟨GoInterface.ok kv, key, r, val⟩ ∗
        etcdReached r ∗ keyCreatedAt pfx key val id r ∗
        ⌜sint.Z lo ≤ sint.Z r ∧ sint.Z r < 2 ^ 63 - 1⌝) ∨
      (concurrency.isPkgErr ErrKeyExists err ∗ ⌜ek = null⌝ ∗ ∃ r : w64, etcdReached r ∗
        etcdPresent pfx key r ∗ ⌜sint.Z lo ≤ sint.Z r⌝) ∨
      (⌜err ≠ GoInterface.nil ∧ ek = null⌝ ∗ kvErr err)) }}

theorem newEphemeralKV.wp_proofRW (hCl : concurrency.Session.Client.spec (GF := GF) (hG := hG))
    (hLe : concurrency.Session.Lease.spec (GF := GF) (hG := hG))
    (hNKV : newKV.specQueue (GF := GF) (hG := hG)) :
    newEphemeralKV.specRW (GF := GF) (hG := hG) := by
  intro s γ client id pfx key val lo
  wp_start as ⟨Hlt, #Hsess, #Hcl, #Hlo, %Hk⟩
  ihave #Hcp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  iunfold rwClient at Hcl
  icases Hcl with ⟨⟨%kv, #HKV, #Hkv, -⟩, -⟩
  wp_auto
  wp_apply hCl s γ client id $$ [$Hcp $Hsess]
  (try wp_auto)
  wp_apply hLe s γ client id $$ [$Hcp $Hsess]
  (try wp_auto)
  wp_apply hNKV kv pfx key val id lo $$ [$Hlt $Hpkg $Hkv $Hlo] as %rk %err ⟨Hlt, Hres⟩
  · ipureintro; exact Hk
  icases Hres with (⟨%Heq, %r, Hrk, #Hr, #Hc, %Hrr⟩ | ⟨#Herr, %Hrk, %r, #Hr, #Hp, %Hlr⟩ | ⟨%Hne, #Hce⟩)
  · subst Heq
    unfold ownRemoteKV RemoteKVSt.val'
    icases Hrk with ⟨Hrk, %Hkl⟩
    wp_auto
    irename «$r0» => Hek
    generalize «$r0_ptr» = ek at *
    iStructNamed Hek
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists kv, r
    unfold ownEphemeralKV ownRemoteKV RemoteKVSt.val'
    iframe HKV Hr Hc
    iframe
    ipureintro; exact ⟨Hkl, Hrr⟩
  · ihave %Hne : ⌜err ≠ GoInterface.nil⌝ $$ [Herr]
    · unfold concurrency.isPkgErr; icases Herr with ⟨-, %H⟩; ipureintro; exact H
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright; ileft
    iframe Herr
    isplitr
    · ipureintro; rfl
    iexists r
    iframe Hr Hp
    ipureintro; exact Hlr
  · obtain ⟨Hne, -⟩ := Hne
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    iright; iright
    iframe Hce
    ipureintro; exact ⟨Hne, rfl⟩

abbrev newUniqueEphemeralKV.specRW : Prop :=
  ∀ (s : Loc) (γ : concurrency.SessionNames) (client : Loc) (id : w64) (pfx kp val : GoString)
    (lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗ levelTok 0 ∗ (concurrency.isSession s γ client id ∗ rwClient client pfx id ∗
      etcdReached lo ∗ ⌜pfx <+: kp ∧ kp.length ≤ recipesPfxMax + 2 ^ 10 ∧ val.length ≤ recipesStrMax⌝) }}
    (App (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.newUniqueEphemeralKV))
      (Val #s)) (Val #kp)) (Val #val))
  {{ (ek : Loc) (err : GoInterface), RET (PairV #ek #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (kv : GoInterfaceOk) (key : GoString) (r : w64),
        clientKVAddr client ↦□ GoInterface.ok kv ∗
        ownEphemeralKV ek ⟨GoInterface.ok kv, key, r, val⟩ ∗
        etcdReached r ∗ keyCreatedAt pfx key val id r ∗
        ⌜(kp ++ go!"/") <+: key ∧ sint.Z lo ≤ sint.Z r ∧ sint.Z r < 2 ^ 63 - 1 ∧
          ∃ t : w64, key = kp ++ go!"/" ++ _root_.Perennial.fmt.decimal (sint.Z t)⌝) ∨
      ⌜err ≠ GoInterface.nil ∧ ek = null⌝) }}

theorem newUniqueEphemeralKV.wp_proofRW [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (hNEKV : newEphemeralKV.specRW (GF := GF) (hG := hG)) :
    newUniqueEphemeralKV.specRW (GF := GF) (hG := hG) := by
  intro s γ client id pfx kp val lo
  wp_start as ⟨Hlt, #Hsess, #Hcl, #Hlo, %Hk⟩
  imod machineClockLb_min with #Hmclk
  ihave Hri : (recipesInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hri with ⟨⟨%eK, #HeK, %HeKl⟩, -, -, -⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  ihave #Herr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  wp_auto
  irename «prefix» => Hprefix
  ihave IH : iprop(∃ (ek0 : Loc) (err0 : GoInterface),
      "Hek" ∷ ek_ptr ↦ ek0 ∗ "Herr0" ∷ err_ptr ↦ err0 ∗ "Hs" ∷ s_ptr ↦ s ∗
      "Hpre" ∷ prefix_ptr ↦ kp ∗ "Hval" ∷ val_ptr ↦ val) $$ [ek err s Hprefix val]
  · iexists _, _
    iframe
  wp_for IH
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %t -
  wp_apply time.Time.wp_UnixNano' t as %x -
  (try wp_auto)
  wp_apply wp_slice_literal
  try (isplitr; (ipureintro; rfl))
  iintro %sla ⟨Hargs, -⟩
  (try wp_auto)
  wp_apply fmt.wp_Sprintf_pure _root_.Perennial.fmt.wp_Sprintf go!"%s/%v"
    [.dir none _root_.Perennial.fmt.verb_s, .lit go!"/", .dir none _root_.Perennial.fmt.verb_v] _ _ _ _ (by fmt_encode) ?fits ?pa
    $$ [$Hfmt $Hargs] as %key ⟨-, %Hkey⟩
  case pa =>
    rw [show sint.nat (W64 (0 + 1)) = 1 by rfl]
    simp only [List.set_cons_succ, List.set_cons_zero]
    exact .str _ _ _ (.int _ _ _ _ (.int64 x) .nil)
  case fits => fmt_fits
  have Hkey' : key = kp ++ go!"/" ++ _root_.Perennial.fmt.decimal (sint.Z x) := by
    simp (config := { decide := true }) [_root_.Perennial.fmt.dirOutFn, Hkey, _root_.Perennial.fmt.render, _root_.Perennial.fmt.decimalPad_zero]
  have Hpk : pfx <+: key := Hk.1.trans (by rw [Hkey', List.append_assoc]; exact List.prefix_append _ _)
  wp_apply hNEKV s γ client id pfx key val lo $$ [$Hlt $Hpkg $Hsess $Hcl $Hlo] as %ek %err ⟨Hlt, Hres⟩
  · ipureintro; exact ⟨Hpk, uniqueKey_length_le x Hk.2.1 Hkey', Hk.2.2⟩
  icases Hres with (⟨%Heq, %kv, %r, #HKV, Hek', #Hr, #Hc, %Hrr⟩ | ⟨#HerrK, %Hek, -⟩ |
    ⟨⟨%Hne, %Hek⟩, #Hce⟩)
  · -- Return the newly created key.
    subst Heq
    wp_auto
    wp_for_post
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    ileft
    isplitr
    · ipureintro; rfl
    iexists kv, key, r
    iframe HKV Hek' Hr Hc
    ipureintro
    refine ⟨by rw [Hkey']; exact List.prefix_append _ _, Hrr.1, Hrr.2, x, Hkey'⟩
  · -- Retry when errors.Is recognizes ErrKeyExists.
    unfold concurrency.isPkgErr
    icases HerrK with ⟨#HerrK, %Hne⟩
    icombine HeK HerrK gives %Heq
    subst Heq
    wp_auto
    wp_apply errors.wp_Is_leaf eK (GoInterface.ok eK) HeKl.2.1 HeKl.2.2
      (fun tii h => by cases h; exact HeKl.1) (errors.treeTyped_pointer eK _ HeKl.1) $$ [$Herr]
    (try wp_auto)
    wp_for_post
    simp only [named]
    iframe
  · -- For other errors the proof covers both outcomes of errors.Is.
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    wp_apply wp_IsExists e eK HeKl $$ [$Herr $Hce] as %b -
    cases b
    · (try wp_auto)
      wp_for_post
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      ipureintro; exact ⟨Hne, Hek⟩
    · (try wp_auto)
      wp_for_post
      simp only [named]
      iframe

abbrev newUniqueEphemeralKey.specRW : Prop :=
  ∀ (s : Loc) (γ : concurrency.SessionNames) (client : Loc) (id : w64) (pfx kp : GoString)
    (lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗ levelTok 0 ∗ (concurrency.isSession s γ client id ∗ rwClient client pfx id ∗
      etcdReached lo ∗ ⌜pfx <+: kp ∧ kp.length ≤ recipesPfxMax + 2 ^ 10⌝) }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.newUniqueEphemeralKey))
      (Val #s)) (Val #kp))
  {{ (ek : Loc) (err : GoInterface), RET (PairV #ek #err); levelTok 0 ∗ ((⌜err = GoInterface.nil⌝ ∗ ∃ (kv : GoInterfaceOk) (key : GoString) (r : w64),
        clientKVAddr client ↦□ GoInterface.ok kv ∗
        ownEphemeralKV ek ⟨GoInterface.ok kv, key, r, []⟩ ∗
        etcdReached r ∗ keyCreatedAt pfx key [] id r ∗
        ⌜(kp ++ go!"/") <+: key ∧ sint.Z lo ≤ sint.Z r ∧ sint.Z r < 2 ^ 63 - 1⌝) ∨
      ⌜err ≠ GoInterface.nil ∧ ek = null⌝) }}

theorem newUniqueEphemeralKey.wp_proofRW
    (hNUEKV : newUniqueEphemeralKV.specRW (GF := GF) (hG := hG)) :
    newUniqueEphemeralKey.specRW (GF := GF) (hG := hG) := by
  intro s γ client id pfx kp lo
  wp_start as ⟨Hlt, #Hsess, #Hcl, #Hlo, %Hk⟩
  wp_auto
  wp_apply hNUEKV s γ client id pfx kp [] lo $$ [$Hlt $Hpkg $Hsess $Hcl $Hlo] as %ek %err ⟨Hlt, Hres⟩
  · ipureintro; exact ⟨Hk.1, Hk.2, by simp⟩
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  icases Hres with (⟨%Heq, %kv, %key, %r, #HKV, Hek, #Hr, #Hc, %Hrr⟩ | %H)
  · ileft
    isplitr
    · ipureintro; exact Heq
    iexists kv, key, r
    iframe HKV Hek Hr Hc
    ipureintro; exact ⟨Hrr.1, Hrr.2.1, Hrr.2.2.1⟩
  · iright; ipureintro; exact H

abbrev NewRWMutex.specRW : Prop :=
  ∀ (s : Loc) (γ : concurrency.SessionNames) (client : Loc) (id : w64) (pfx : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗ concurrency.isSession s γ client id ∗
      rwClient client (pfx ++ go!"/") id ∗ context.isClosedchanInit ∗ ⌜pfx.length ≤ recipesPfxMax⌝ }}
    (App (App (Val (@! go_etcd_io.etcd.client.v3.experimental.recipes.NewRWMutex)) (Val #s))
      (Val #pfx))
  {{ (m : Loc), RET #m; isRWNet m s γ client id (pfx ++ go!"/") ∗ rwNetKey m (pfx ++ go!"/") none }}

theorem NewRWMutex.wp_proofRW (hTODO : EtcdGrove.context.TODO.spec (GF := GF) (hG := hG)) :
    NewRWMutex.specRW (GF := GF) (hG := hG) := by
  intro s γ client id pfx
  wp_start as ⟨#Hs, #Hc, #Hcl, %Hpl⟩
  iapply wp_fupd
  wp_auto
  wp_apply hTODO
  (try wp_auto)
  irename «$r0» => Hm
  generalize «$r0_ptr» = m at *
  iStructNamed Hm
  ipersist s
  ipersist ctx
  ipersist pfx
  imodintro
  iapply HΦ
  unfold isRWNet
  iframe #
  isplitr
  · ipureintro; exact ⟨by simp, by simp; word⟩
  unfold rwNetKey
  iexists _
  iframe

abbrev RemoteKV.Delete.specRW : Prop :=
  ∀ (rk : Loc) (st : RemoteKVSt) (pfx : GoString) (lo : w64),
  {{ levelTok 0 ∗ (ownRemoteKV (GF := GF) rk st ∗ rwDeleteKV st.kv pfx ∗ etcdReached lo ∗ ⌜pfx <+: st.key⌝) }}
    (App (Val (rk @!! go.GoType.PointerType RemoteKV.ty @!! go!"Delete")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ (ownRemoteKV rk { st with kv := GoInterface.nil } ∗
      match st.kv with
      | .nil => iprop(⌜err = GoInterface.nil⌝)
      | .ok _ => deleteResult pfx lo (opDeleteModel st.key []) err) }}

theorem RemoteKV.Delete.wp_proofRW (hTODO : EtcdGrove.context.TODO.spec (GF := GF) (hG := hG)) :
    RemoteKV.Delete.specRW (GF := GF) (hG := hG) := by
  intro rk st pfx lo
  rcases st with ⟨kv, key, rev, val⟩
  unfold ownRemoteKV RemoteKVSt.val'
  wp_start as ⟨Hlt, ⟨Hrk, %Hkl⟩, #Hkv, #Hlo, %Hk⟩
  cases kv with
  | nil =>
    wp_auto
    iapply HΦ
    iframe Hlt
    iframe Hrk
    ipureintro; exact ⟨Hkl, rfl⟩
  | ok kv =>
    simp only at Hk
    iunfold rwDeleteKV at Hkv
    irename Hkv => HDel
    wp_auto
    wp_apply hTODO
    (try wp_auto)
    ihave #Hnil := optsAt_nil (GF := GF)
    iunfold isEtcdDeleteKVTodo at HDel
    obtain ⟨hkk, hke⟩ := concurrency.deleteOp_fields key
    wp_apply HDel $$ %key %slice.nil %([] : List (OpFull → OpFull)) %lo [$Hlt $Hnil $Hlo] as %resp %err ⟨Hlt, #Hres⟩
    · (try iframe Hlt)
      ipureintro
      refine ⟨concurrency.deleteOp_not_panics key, ?_, by rw [hke]; simp, rfl, deleteOp_size Hkl⟩
      rw [hkk, hke]; exact concurrency.keyRangeUnder_key pfx key Hk
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    iframe Hrk Hres
    ipureintro; exact Hkl

abbrev RWMutex.waitOnLastRev.specRW : Prop :=
  ∀ (m s : Loc) (γ : concurrency.SessionNames) (client : Loc) (id : w64) (pfx bp : GoString)
    (ek : Loc) (st : RemoteKVSt) (lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗ levelTok 0 ∗ (isRWNet m s γ client id pfx ∗ rwNetKey m pfx (some (ek, st)) ∗ etcdReached lo ∗
      ⌜pfx <+: bp ∧ 0 < sint.Z st.rev ∧ bp.length ≤ recipesStrMax⌝) }}
    (App (Val (m @!! go.GoType.PointerType RWMutex.ty @!! go!"waitOnLastRev")) (Val #bp))
  {{ (done : Bool) (err : GoInterface), RET (PairV #done #err); levelTok 0 ∗ (rwNetKey m pfx (some (ek, st)) ∗
      ((⌜done = true ∧ err = GoInterface.nil⌝ ∗ ∃ (R : w64) (s' : List EtcdKv), etcdReached R ∗
          □ etcdState R pfx s' ∗ ⌜sint.Z lo ≤ sint.Z R ∧ RWBlockFree bp st.rev s'⌝) ∨
        ⌜done = false⌝)) }}

theorem RWMutex.waitOnLastRev.wp_proofRW
    (wp_Client : concurrency.Session.Client.spec (GF := GF) (hG := hG))
    (wp_WithLastRev : WithLastRev.spec (GF := GF) (hG := hG))
    (wp_Revision : RemoteKV.Revision.spec (GF := GF) (hG := hG))
    (wp_WithMaxModRev : WithMaxModRev.spec (GF := GF) (hG := hG))
    (wp_WaitEvents : WaitEvents.specQueue (GF := GF) (hG := hG)) :
    RWMutex.waitOnLastRev.specRW (GF := GF) (hG := hG) := by
  intro m s γ client id pfx bp ek st lo
  unfold rwNetKey
  wp_start as ⟨Hlt, #Hm, ⟨Hmk, Hek, #Hkv, %Hk⟩, #Hlo, %Hp⟩
  ihave #Hm' := Hm
  iunfold isRWNet at Hm'
  icases Hm' with ⟨#Hms, #Hmctx, #Hmpfx, %Hpfx, #Hsess, #Hcl, #Hclosed⟩
  iunfold rwClient at Hcl
  icases Hcl with ⟨⟨%kv, #HKVf, -, #HKV, -⟩, #Hwatch⟩
  ihave #Hcp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_Client s γ client id $$ [$Hcp $Hsess]
  (try wp_auto)
  wp_apply wp_WithLastRev as %sl1 ⟨#Hsl1, Hcap1⟩
  wp_method_call
  wp_auto
  unfold ownEphemeralKV
  wp_apply wp_Revision $$ [$Hek] as Hek
  wp_apply wp_WithMaxModRev (st.rev - W64 1) as %f #Hf
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %sl ⟨Hsl, -⟩
  ipersist Hsl
  generalize hsl : slice.mk sl _ _ = litSl
  ihave #Hsl1' := Hsl1
  iunfold optsAt at Hsl1'
  icases Hsl1' with ⟨%fs1, #Hfs1, %Hlen1, #Hf1⟩
  wp_auto
  wp_apply wp_slice_append_persistent sl1 fs1 litSl [f] DFrac.discard $$ [$Hfs1 $Hcap1 $Hsl]
    as %gsl ⟨#Hgsl, -, -⟩
  ihave #Hopts : optsAt gsl (withTopM (W64 3) (W64 2) ++ [withMaxModRevM (st.rev - W64 1)]) $$ []
  · iunfold optsAt
    iexists fs1 ++ [f]
    iframe Hgsl
    isplitr
    · ipureintro; simp [Hlen1]
    imodintro
    iintro %i %f' %g %Hf' %Hg
    rcases Nat.lt_or_ge i fs1.length with h | h
    · rw [List.getElem?_append_left h] at Hf'
      rw [List.getElem?_append_left (by rw [← Hlen1]; exact h)] at Hg
      iapply Hf1 $$ %i %f' %g %Hf' %Hg
    · rw [List.getElem?_append_right h] at Hf'
      rw [List.getElem?_append_right (by rw [← Hlen1]; exact h)] at Hg
      rw [← Hlen1] at Hg
      rcases Nat.lt_or_ge (i - fs1.length) 1 with h' | h'
      · have h0 : i - fs1.length = 0 := by omega
        rw [h0] at Hf' Hg
        cases Hf'; cases Hg; iexact Hf
      · rw [List.getElem?_eq_none (by simp; omega)] at Hf'
        cases Hf'
  ihave #Hopts' := optsAt_res gsl _ iprop(True) $$ Hopts
  iunfold isEtcdKVTodo at HKV
  have hbp : bp ≠ [] := by
    intro h; subst h; exact Hpfx.1 (List.prefix_nil.1 Hp.1)
  ihave #HG := HKV $$ %bp %gsl %(withTopM (W64 3) (W64 2) ++ [withMaxModRevM (st.rev - W64 1)])
    %iprop(True) %lo
  wp_apply HG $$ [Hlt] as %gresp %gerr ⟨Hlt, -, #Hgres, -⟩
  · (try iframe Hlt)
    iframe Hopts' Hlo
    ipureintro
    exact ⟨lastRevOp_not_panics _, lastRevOp_t bp _, by
      simp [OpFull.getExact, op_simps] <;> (try split) <;> (try simp) <;> (try decide) <;> (try word), (by simp [op_simps] <;> (try split) <;> (try simp) <;> (try decide)),
      topOp_size (W64 3) (W64 2) _ (optsKeep_cons (withMaxModRevM_keep _) (optsKeep_nil _ _ _)) Hp.2.2⟩
  have Hop : opGetModel bp (withTopM (W64 3) (W64 2) ++ [withMaxModRevM (st.rev - W64 1)]) =
      lastRevOp bp (st.rev - W64 1) := rfl
  rw [Hop]
  iunfold kvGetResultR at Hgres
  icases Hgres with (%Hgne | ⟨%Hgnil, %R, #HgRev, #HRR, %HRle, Hgr⟩)
  · obtain ⟨e, rfl⟩ : ∃ e, gerr = GoInterface.ok e := by
      cases gerr with
      | nil => exact absurd rfl Hgne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    simp only
    iframe Hmk Hek Hkv
    isplitr
    · ipureintro; exact Hk
    iright; ipureintro; trivial
  subst Hgnil
  obtain ⟨Hrev0, Hser, HnP⟩ := lastRevOp_rev pfx bp (st.rev - W64 1)
  have HRle' : sint.Z lo ≤ sint.Z R := HRle.1 Hser
  rw [ite_eq_right (c := (lastRevOp bp (st.rev - W64 1)).isPrefixGet pfx = true) (by rw [HnP]; simp)]
  unfold getRespRange
  rw [ite_eq_left (show (lastRevOp bp (st.rev - W64 1)).base.rev = W64 0 ∧
      KeyRangeUnder pfx (lastRevOp bp (st.rev - W64 1)).key
        (lastRevOp bp (st.rev - W64 1)).base.rangeEnd from
    ⟨Hrev0, lastRevOp_under pfx bp _ hbp Hp.1⟩)]
  icases Hgr with ⟨%s', %gsl', %gps, %gkvs, #Hs', %Hwf', #Hgsl', #Hgps, #Hgkvs, %Hgok⟩
  obtain ⟨Hempty, Hmem⟩ := lastRevOp_kvs bp _ s' gkvs hbp Hgok
  iunfold kvPtrsAt at Hgkvs
  icases Hgkvs with ⟨%Hgl, #Hgkv⟩
  ihave %Hgsl := ownSlice_len $$ Hgps
  wp_auto
  wp_if_destruct
  · -- The range contains no blocking key.
    have Hnil : gkvs = [] := by
      apply List.eq_nil_of_length_eq_zero
      rw [← Hgl, Hgsl.1, Hif]; rfl
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    simp only
    iframe Hmk Hek Hkv
    isplitr
    · ipureintro; exact Hk
    ileft
    isplitr
    · ipureintro; simp
    iexists R, s'
    iframe HRR Hs'
    ipureintro
    refine ⟨HRle', fun v hv hvp => ?_⟩
    obtain ⟨hn0, hlt⟩ := Hempty Hnil v hv hvp
    have : sint.Z (st.rev - W64 1) = sint.Z st.rev - 1 := by word
    omega
  obtain ⟨kp, Hkp⟩ : ∃ kp, gps[0]? = some kp := by
    cases gps with
    | nil => exfalso; apply Hif; simp at Hgsl; word
    | cons kp _ => exact ⟨kp, rfl⟩
  obtain ⟨w, Hw⟩ : ∃ w, gkvs[0]? = some w := by
    cases gkvs with
    | nil => cases gps with
      | nil => cases Hkp
      | cons _ _ => simp at Hgl
    | cons w _ => exact ⟨w, rfl⟩
  have Hws : w ∈ s' := Hmem w (List.mem_of_getElem? Hw)
  ihave %Hkeys := etcdState_keys _ _ _ $$ Hs'
  rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z gsl'.len by
    constructor
    · word
    · have : gps.length ≠ 0 := by intro h; rw [List.length_eq_zero_iff] at h; subst h; cases Hkp
      have := Hgsl.1
      word)]
  icases ownSlice_elem_acc (sint.Z (W64 0)) kp gsl' DFrac.discard gps (by word) (by simpa using Hkp)
    $$ Hgps with ⟨#Hkpe, -⟩
  ihave #Hwv := Hgkv $$ %0 %kp %w %Hkp %Hw
  iunfold kvValAt at Hwv
  icases Hwv with ⟨%keySl, %valSl, #Hkey, #HkeySl, -⟩
  wp_auto
  wp_apply wp_bytes_to_string keySl w.key DFrac.discard $$ [$HkeySl] as -
  iclear HG HKV
  wp_method_call
  wp_auto
  wp_apply wp_Revision $$ [$Hek] as Hek
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %esl ⟨Hesl, -⟩
  ipersist Hesl
  wp_apply wp_WaitEvents client pfx w.key st.rev _ [W32 1] (W32 1) $$ [$Hclosed $Hwatch $Hesl]
    as %ev %werr Hwr
  · ipureintro; exact ⟨rfl, Hwf'.2 w Hws, by have hk := Hkeys w Hws; unfold etcdKeyMax at hk; word⟩
  icases Hwr with (⟨%Hwnil, -⟩ | %Hwne)
  rotate_left
  · obtain ⟨e, rfl⟩ : ∃ e, werr = GoInterface.ok e := by
      cases werr with
      | nil => exact absurd rfl Hwne
      | ok e => exact ⟨e, rfl⟩
    (try wp_auto)
    iapply HΦ
    iframe Hlt
    simp only
    iframe Hmk Hek Hkv
    isplitr
    · ipureintro; exact Hk
    iright; ipureintro; trivial
  subst Hwnil
  (try wp_auto)
  iapply HΦ
  iframe Hlt
  simp only
  iframe Hmk Hek Hkv
  isplitr
  · ipureintro; exact Hk
  iright; ipureintro; trivial

abbrev RWMutex.RUnlock.specRW : Prop :=
  ∀ (m : Loc) (pfx : GoString) (ek : Loc) (st : RemoteKVSt) (lo : w64),
  {{ levelTok 0 ∗ (rwNetKey (GF := GF) m pfx (some (ek, st)) ∗ etcdReached lo) }}
    (App (Val (m @!! go.GoType.PointerType RWMutex.ty @!! go!"RUnlock")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ (rwNetKey m pfx (some (ek, { st with kv := GoInterface.nil })) ∗ rwUnlockResult pfx st lo err) }}

theorem RWMutex.RUnlock.wp_proofRW (wp_Delete : RemoteKV.Delete.specRW (GF := GF) (hG := hG)) :
    RWMutex.RUnlock.specRW (GF := GF) (hG := hG) := by
  intro m pfx ek st lo
  unfold rwNetKey
  wp_start as ⟨Hlt, ⟨Hmk, Hek, #Hkv, %Hk⟩, #Hlo⟩
  wp_auto
  wp_method_call
  wp_auto
  unfold ownEphemeralKV
  wp_apply wp_Delete _ st pfx lo $$ [$Hlt $Hek $Hkv $Hlo] as %err ⟨Hlt, Hek, Hres⟩
  · ipureintro; exact Hk
  iapply HΦ
  iframe Hlt
  simp only
  iframe Hmk Hek
  isplitr
  · unfold rwDeleteKV
    isplitr
    · itrivial
    ipureintro; exact Hk
  unfold rwUnlockResult
  rcases hkv : st.kv with kv | _
  · simp only
    iunfold deleteResult at Hres
    icases Hres with (%Hne | ⟨%Hnil, %r, %s, #Hr, %Hrs, #Hst⟩)
    · ileft; ipureintro; exact Hne
    iright
    isplitr
    · ipureintro; exact Hnil
    iexists r
    iframe Hr
    isplitr
    · iapply concurrency.deleteTxn_absent pfx st.key r s $$ Hst
    ipureintro; exact Hrs.1
  · simp only
    iexact Hres

abbrev RWMutex.RLock.specRW : Prop :=
  ∀ (m s : Loc) (γ : concurrency.SessionNames) (client : Loc) (id : w64) (pfx : GoString)
    (o : Option (Loc × RemoteKVSt)) (lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗ levelTok 0 ∗ (isRWNet m s γ client id pfx ∗ rwNetKey m pfx o ∗ etcdReached lo) }}
    (App (Val (m @!! go.GoType.PointerType RWMutex.ty @!! go!"RLock")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ (rwNetResult m pfx id .read lo err) }}

theorem RWMutex.RLock.wp_proofRW
    (wp_newUniqueEphemeralKey : newUniqueEphemeralKey.specRW (GF := GF) (hG := hG))
    (wp_waitOnLastRev : RWMutex.waitOnLastRev.specRW (GF := GF) (hG := hG)) :
    RWMutex.RLock.specRW (GF := GF) (hG := hG) := by
  intro m s γ client id pfx o lo
  wp_start as ⟨Hlt, #Hm, Hmk, #Hlo⟩
  ihave #Hm' := Hm
  iunfold isRWNet at Hm'
  icases Hm' with ⟨#Hms, #Hmctx, #Hmpfx, %Hpfx, #Hsess, #Hcl, #Hclosed⟩
  wp_auto
  wp_apply wp_newUniqueEphemeralKey s γ client id pfx (pfx ++ go!"read") lo
    $$ [$Hlt $Hsess $Hcl $Hlo] as %ek %err ⟨Hlt, Hres⟩
  · ipureintro; exact ⟨List.prefix_append _ _, by simp; word⟩
  icases Hres with (⟨%Hnil, %kv, %key, %r, #HKVf, Hek, #Hr, #Hc, %Hkr⟩ | %Hne)
  rotate_left
  · obtain ⟨Hne, -⟩ := Hne
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    unfold rwNetResult
    iright
    isplitr
    · ipureintro; exact Hne
    iexists o
    iexact Hmk
  subst Hnil
  ihave #Hc' := Hc
  iunfold keyCreatedAt at Hc'
  icases Hc' with ⟨-, %sc, -, %Hcp⟩
  ihave ⟨%ek0, Hmk⟩ := rwNetKey_field m pfx o $$ Hmk
  wp_auto
  ihave Hmk := rwNetKey_new m client id pfx (pfx ++ go!"read") key kv ek r
    (List.prefix_append _ _) Hkr.1 $$ [$Hmk $Hek $HKVf $Hcl]
  ihave IH : iprop("Hmk" ∷ rwNetKey m pfx (some (ek, ⟨GoInterface.ok kv, key, r, []⟩))) $$ [Hmk]
  · simp only [named]; iexact Hmk
  wp_for IH
  wp_apply wp_waitOnLastRev m s γ client id pfx (pfx ++ go!"write") ek _ r $$ [$Hlt $Hm $Hmk $Hr]
    as %done %werr ⟨Hlt, Hmk, Hw⟩
  · ipureintro; exact ⟨List.prefix_append _ _, Hcp.1, by simp; word⟩
  icases Hw with (⟨%Hd, %R, %s', #HR, #Hs', %HRs⟩ | %Hd)
  · obtain ⟨rfl, rfl⟩ := Hd
    wp_auto
    wp_for_post
    iapply HΦ
    iframe Hlt
    unfold rwNetResult
    ileft
    isplitr
    · ipureintro; rfl
    iexists ek, _, R
    iframe Hmk Hc HR
    isplitr
    · unfold rwHeldAt
      iexists s'
      iframe Hs'
      ipureintro; exact ⟨Hkr.1, Hcp.1, HRs.1, HRs.2⟩
    ipureintro; exact ⟨Hkr.2.1, fun h => by cases h⟩
  subst Hd
  cases werr with
  | ok e =>
    wp_auto
    wp_for_post
    iapply HΦ
    iframe Hlt
    unfold rwNetResult
    iright
    isplitr
    · ipureintro; intro h; cases h
    iexists _
    iexact Hmk
  | nil =>
    wp_auto
    wp_for_post
    iframe

abbrev RWMutex.Unlock.specRW : Prop :=
  ∀ (m : Loc) (pfx : GoString) (ek : Loc) (st : RemoteKVSt) (lo : w64),
  {{ levelTok 0 ∗ (rwNetKey (GF := GF) m pfx (some (ek, st)) ∗ etcdReached lo) }}
    (App (Val (m @!! go.GoType.PointerType RWMutex.ty @!! go!"Unlock")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ (rwNetKey m pfx (some (ek, { st with kv := GoInterface.nil })) ∗ rwUnlockResult pfx st lo err) }}

theorem RWMutex.Unlock.wp_proofRW (wp_Delete : RemoteKV.Delete.specRW (GF := GF) (hG := hG)) :
    RWMutex.Unlock.specRW (GF := GF) (hG := hG) := by
  intro m pfx ek st lo
  unfold rwNetKey
  wp_start as ⟨Hlt, ⟨Hmk, Hek, #Hkv, %Hk⟩, #Hlo⟩
  wp_auto
  wp_method_call
  wp_auto
  unfold ownEphemeralKV
  wp_apply wp_Delete _ st pfx lo $$ [$Hlt $Hek $Hkv $Hlo] as %err ⟨Hlt, Hek, Hres⟩
  · ipureintro; exact Hk
  iapply HΦ
  iframe Hlt
  simp only
  iframe Hmk Hek
  isplitr
  · unfold rwDeleteKV
    isplitr
    · itrivial
    ipureintro; exact Hk
  unfold rwUnlockResult
  rcases hkv : st.kv with kv | _
  · simp only
    iunfold deleteResult at Hres
    icases Hres with (%Hne | ⟨%Hnil, %r, %s, #Hr, %Hrs, #Hst⟩)
    · ileft; ipureintro; exact Hne
    iright
    isplitr
    · ipureintro; exact Hnil
    iexists r
    iframe Hr
    isplitr
    · iapply concurrency.deleteTxn_absent pfx st.key r s $$ Hst
    ipureintro; exact Hrs.1
  · simp only
    iexact Hres

abbrev RWMutex.Lock.specRW : Prop :=
  ∀ (m s : Loc) (γ : concurrency.SessionNames) (client : Loc) (id : w64) (pfx : GoString)
    (o : Option (Loc × RemoteKVSt)) (lo : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.experimental.recipes ∗ levelTok 0 ∗ (isRWNet m s γ client id pfx ∗ rwNetKey m pfx o ∗ etcdReached lo) }}
    (App (Val (m @!! go.GoType.PointerType RWMutex.ty @!! go!"Lock")) (Val #()))
  {{ (err : GoInterface), RET #err; levelTok 0 ∗ (rwNetResult m pfx id .write lo err) }}

theorem RWMutex.Lock.wp_proofRW
    (wp_newUniqueEphemeralKey : newUniqueEphemeralKey.specRW (GF := GF) (hG := hG))
    (wp_waitOnLastRev : RWMutex.waitOnLastRev.specRW (GF := GF) (hG := hG)) :
    RWMutex.Lock.specRW (GF := GF) (hG := hG) := by
  intro m s γ client id pfx o lo
  wp_start as ⟨Hlt, #Hm, Hmk, #Hlo⟩
  ihave #Hm' := Hm
  iunfold isRWNet at Hm'
  icases Hm' with ⟨#Hms, #Hmctx, #Hmpfx, %Hpfx, #Hsess, #Hcl, #Hclosed⟩
  wp_auto
  wp_apply wp_newUniqueEphemeralKey s γ client id pfx (pfx ++ go!"write") lo
    $$ [$Hlt $Hsess $Hcl $Hlo] as %ek %err ⟨Hlt, Hres⟩
  · ipureintro; exact ⟨List.prefix_append _ _, by simp; word⟩
  icases Hres with (⟨%Hnil, %kv, %key, %r, #HKVf, Hek, #Hr, #Hc, %Hkr⟩ | %Hne)
  rotate_left
  · obtain ⟨Hne, -⟩ := Hne
    obtain ⟨e, rfl⟩ : ∃ e, err = GoInterface.ok e := by
      cases err with
      | nil => exact absurd rfl Hne
      | ok e => exact ⟨e, rfl⟩
    wp_auto
    iapply HΦ
    iframe Hlt
    unfold rwNetResult
    iright
    isplitr
    · ipureintro; exact Hne
    iexists o
    iexact Hmk
  subst Hnil
  ihave #Hc' := Hc
  iunfold keyCreatedAt at Hc'
  icases Hc' with ⟨-, %sc, -, %Hcp⟩
  ihave ⟨%ek0, Hmk⟩ := rwNetKey_field m pfx o $$ Hmk
  wp_auto
  ihave Hmk := rwNetKey_new m client id pfx (pfx ++ go!"write") key kv ek r
    (List.prefix_append _ _) Hkr.1 $$ [$Hmk $Hek $HKVf $Hcl]
  ihave IH : iprop("Hmk" ∷ rwNetKey m pfx (some (ek, ⟨GoInterface.ok kv, key, r, []⟩))) $$ [Hmk]
  · simp only [named]; iexact Hmk
  wp_for IH
  wp_apply wp_waitOnLastRev m s γ client id pfx pfx ek _ r $$ [$Hlt $Hm $Hmk $Hr]
    as %done %werr ⟨Hlt, Hmk, Hw⟩
  · ipureintro; exact ⟨List.prefix_refl _, Hcp.1, by word⟩
  icases Hw with (⟨%Hd, %R, %s', #HR, #Hs', %HRs⟩ | %Hd)
  · obtain ⟨rfl, rfl⟩ := Hd
    wp_auto
    wp_for_post
    iapply HΦ
    iframe Hlt
    unfold rwNetResult
    ileft
    isplitr
    · ipureintro; rfl
    iexists ek, _, R
    iframe Hmk Hc HR
    isplitr
    · unfold rwHeldAt
      iexists s'
      iframe Hs'
      ipureintro; exact ⟨Hkr.1, Hcp.1, HRs.1, HRs.2⟩
    ipureintro; exact ⟨Hkr.2.1, fun h => by cases h⟩
  subst Hd
  cases werr with
  | ok e =>
    wp_auto
    wp_for_post
    iapply HΦ
    iframe Hlt
    unfold rwNetResult
    iright
    isplitr
    · ipureintro; intro h; cases h
    iexists _
    iexact Hmk
  | nil =>
    wp_auto
    wp_for_post
    iframe

end Perennial.EtcdGrove.recipes
end
