/-
**Why a put or a range read was refused, by the gRPC error's description** (error reasons, 2026-12-22): what a client's
error outcome at a denial's or an empty user's text (`permissionDeniedDesc`, `userEmptyDesc`: `authnNeverDescs`) says.
`togRPCError` gives those two texts to `auth.ErrPermissionDenied` and `auth.ErrUserEmpty` only (`permDescOf`), and the
server's `putWhy` and `rangeRefuseWhy` say why `Put` and `Range` return those: `putRefusedD`, `rangeRefusedD`, the
handlers' specs' vocabulary (`client.etcdPutSpecMW`, `client.etcdRangeSpecMW`), heap-free as the specs are.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.PutWhy
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadWhy
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Defs
public import Proof.go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdErrorVar

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace v3rpc

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

/-! ### The messages of errors the map does not know -/

/-- **The descriptions that tell one server error** (#89, 2026-12-24): the no-space one, of `errors.ErrNoSpace`, and a denial's and
an empty user's (`authnNeverDescs`), of `auth.ErrPermissionDenied` and `auth.ErrUserEmpty` (`permDescOf`, `util.go`). -/
def soloErrDescs : List GoString := go_etcd_io.etcd.cache.v3.noSpaceDesc :: authnNeverDescs

/-- **A message a write's error can go out with** when `togRPCError` does not know it: no KV refusal's description
(`kvRefusalDescs`), and none that tells another error (`soloErrDescs`: no space, a denial, an empty user). -/
def kvMsgOk (m : GoString) : Prop :=
  m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs ∧ m ∉ soloErrDescs

instance kvMsgOk_decidable (m : GoString) : Decidable (kvMsgOk m) := by unfold kvMsgOk; infer_instance

theorem kvMsgOk_of_prefix (pre s : GoString)
    (h : ∀ d ∈ go_etcd_io.etcd.cache.v3.kvRefusalDescs ++ soloErrDescs, ¬ pre <+: d) : kvMsgOk (pre ++ s) :=
  ⟨fun hm => h _ (List.mem_append_left _ hm) ⟨s, rfl⟩, fun hm => h _ (List.mem_append_right _ hm) ⟨s, rfl⟩⟩

/-- **A message a range read's error can go out with** when `togRPCError` does not know it: `rangeErrMsgOk`, and none
that tells another error (`soloErrDescs`). -/
def rangeMsgOk (m : GoString) : Prop := rangeErrMsgOk m ∧ m ∉ soloErrDescs

/-- `soloErrDescs`, by its three strings. -/
theorem notSolo_of (m : GoString) (h1 : m ≠ go_etcd_io.etcd.cache.v3.permissionDeniedDesc)
    (h2 : m ≠ go_etcd_io.etcd.cache.v3.userEmptyDesc) (h3 : m ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc) :
    m ∉ soloErrDescs := by
  simp only [soloErrDescs, authnNeverDescs, List.mem_cons, List.not_mem_nil, _root_.or_false]
  exact fun h => h.elim h3 (fun h => h.elim h1 h2)

/-- A message that is `kvMsgOk` is not the no-space one. -/
theorem kvMsgOk_notNoSpace {m : GoString} (h : kvMsgOk m) : m ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc :=
  fun hm => h.2 (by rw [hm]; exact List.Mem.head _)

/-- A request check's error is neither a denial nor an empty user. -/
theorem checkErr_descNever (e : CheckErr) : e.desc ∉ authnNeverDescs := by
  cases e <;> (unfold CheckErr.desc; decide)

/-! ### The reasons, by description -/

section defsHF
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- **The auth store denies `user`, whose token has revision `rv`, one of the permissions `ps`**, as `isOpPermitted`
checks (`auth/store.go:868-906`): the token names a user (`rv ≠ 0`) and is not older than the store (at `sr`, the state
its revision was read at), and for one permission `p` of `ps` the user is absent (at `su`), or without the root role and
not covered by its roles (at `sc`, the permission cache's state). -/
def deniedAt (sr su sc : auth.AuthState) (user : GoString) (rv : Nat) (ps : List apply.Perm3) : Prop :=
  rv ≠ 0 ∧ sr.revision ≤ rv ∧ ∃ p ∈ ps, ∀ u, su.users !! user = some u → ¬ auth.isRoot u ∧
    ∀ u', sc.users !! user = some u' → auth.coversX sc u' p.2.2 p.1 p.2.1 = false

variable {GF : BundledGFunctors} [Gg : GooseGlobalGS HasLC.hasLC GF] [GoLocalContext]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **What a failed `Put`'s description `d` says** (persistent; auth on, no lease): a denial's, that auth is on and the store denies
the principal of the request's token `tok` one of the put's permissions, at the model's auth state after a prefix `L` of
the requested log past the caller's bound `L₁`; an empty user's, that auth is on at such a state. Any other, nothing. -/
def putRefusedD (T : IProp GF) (M : auth.AuthMode) (ρ : ReqNames) (tok : Option GoString) (o : OpFull)
    (L₁ : List EntryModel) (d : GoString) : IProp GF :=
  iprop((⌜d = go_etcd_io.etcd.cache.v3.permissionDeniedDesc⌝ →
      ∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (L : List EntryModel),
        principalBound T M tok (some info) ∗ srvReqLogLb ρ.raft L ∗
        ⌜L₁ <+: L ∧ (kvAuth ρ.kv L).enabled = true ∧ deniedAt (kvAuth ρ.kv L) (kvAuth ρ.kv L) (kvAuth ρ.kv L) info.Username'
          (uint.nat info.Revision') (apply.putPerms o)⌝) ∗
    (⌜d = go_etcd_io.etcd.cache.v3.userEmptyDesc⌝ →
      ∃ L : List EntryModel, srvReqLogLb ρ.raft L ∗ ⌜L₁ <+: L ∧ (kvAuth ρ.kv L).enabled = true⌝))

instance putRefusedD_persistent (T : IProp GF) [Persistent T] (M : auth.AuthMode) (ρ : ReqNames)
    (tok : Option GoString) (o : OpFull) (L₁ : List EntryModel) (d : GoString) :
    Persistent (putRefusedD T M ρ tok o L₁ d) := by
  unfold putRefusedD; infer_instance

/-- **What a failed `Range`'s description `d` says** (persistent; auth on, the auth names `γa`): as `putRefusedD`, the
states recorded by the auth store at indexes at least `m`, for some `m ≥ n` the store has published, which, for a
linearizable read, is no older than the auth state the committed log through the read index `c` left (`authFloorAt`). -/
def rangeRefusedD (T : IProp GF) (M : auth.AuthMode) (γr : ReadNames) (c : w64) (n : Nat) (tok : Option GoString)
    (o : OpFull) (d : GoString) : IProp GF :=
  match M with
  | .on γa => iprop((⌜d = go_etcd_io.etcd.cache.v3.permissionDeniedDesc⌝ →
        ∃ (m : Nat) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (je j ju jc : Nat) (se sr su sc : auth.AuthState),
          auth.authPubLbM (.on γa) m ∗
          (if o.base.serializable then iprop(True) else authFloorAt (.on γa) γr c m) ∗
          principalBound T (.on γa) tok (some info) ∗ auth.authStateAt γa je se ∗ auth.authStateAt γa j sr ∗ auth.authStateAt γa ju su ∗
          auth.authStateAt γa jc sc ∗
          ⌜n ≤ m ∧ (m ≤ je ∧ se.enabled = true) ∧ m ≤ j ∧ m ≤ ju ∧ m ≤ jc ∧ deniedAt sr su sc info.Username' (uint.nat info.Revision')
            [(o.key, o.base.rangeEnd, .read)]⌝) ∗
      (⌜d = go_etcd_io.etcd.cache.v3.userEmptyDesc⌝ → ∃ (m j : Nat) (st : auth.AuthState),
          auth.authPubLbM (.on γa) m ∗
          (if o.base.serializable then iprop(True) else authFloorAt (.on γa) γr c m) ∗ auth.authStateAt γa j st ∗
          ⌜n ≤ m ∧ m ≤ j ∧ st.enabled = true⌝))
  | _ => iprop(True)

instance rangeRefusedD_persistent (T : IProp GF) [Persistent T] (M : auth.AuthMode) (γr : ReadNames) (c : w64)
    (n : Nat) (tok : Option GoString) (o : OpFull) (d : GoString) :
    Persistent (rangeRefusedD T M γr c n tok o d) := by
  unfold rangeRefusedD; split
  · cases o.base.serializable <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  · infer_instance

/-- Another description says nothing of the put. -/
theorem putRefusedD_other (T : IProp GF) (M : auth.AuthMode) (ρ : ReqNames) (tok : Option GoString) (o : OpFull)
    (L₁ : List EntryModel) (d : GoString) (h : d ∉ authnNeverDescs) : ⊢ putRefusedD T M ρ tok o L₁ d := by
  unfold putRefusedD
  isplitr
  · iintro %hm; subst hm; exact absurd (by simp [authnNeverDescs]) h
  · iintro %hm; subst hm; exact absurd (by simp [authnNeverDescs]) h

/-- Another description says nothing of the read. -/
theorem rangeRefusedD_other (T : IProp GF) (M : auth.AuthMode) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (o : OpFull) (d : GoString) (h : d ∉ authnNeverDescs) :
    ⊢ rangeRefusedD T M γr c n tok o d := by
  cases M with
  | offN _ => unfold rangeRefusedD; itrivial
  | any => unfold rangeRefusedD; itrivial
  | on γa =>
    unfold rangeRefusedD
    isplitr
    · iintro %hm; subst hm; exact absurd (by simp [authnNeverDescs]) h
    · iintro %hm; subst hm; exact absurd (by simp [authnNeverDescs]) h

end defsHF

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The context's two errors have a description of `P`** (persistent). -/
def ctxDescP (P : GoString → Prop) : IProp GF :=
  iprop(□ ∀ x : GoInterface, ((globalAddr _root_.Perennial.context.Canceled ↦□ x : IProp GF) ∨
      (globalAddr _root_.Perennial.context.DeadlineExceeded ↦□ x : IProp GF)) -∗
    ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs x m ∗ ⌜P m⌝)

instance ctxDescP_persistent (P : GoString → Prop) : Persistent (ctxDescP (GF := GF) P) := by
  unfold ctxDescP; infer_instance

/-- **An `errors.New` error's description is its message** (its `Error()` reads the cell). -/
theorem descIs_of_cell (y : Loc) (m : GoString) :
    EtcdGrove.errStrCell (GF := GF) y m ⊢ go_etcd_io.etcd.cache.v3.descIs
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #y) m := by
  iintro #Hy
  have hl := EtcdGrove.errorString_errLeaf y
  iapply go_etcd_io.etcd.cache.v3.descIs_of_msg
    ⟨go.GoType.PointerType _root_.Perennial.errors.errorString.ty, #y⟩ m
    (go_etcd_io.etcd.cache.v3.ptrTy_ne_etcdError _)
    (by
      show methodSet (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) !!
        go!"GRPCStatus" ≠ _
      rw [hl.2.2.2.1]; simp)
  iunfold go_etcd_io.etcd.cache.v3.errorMsgIs
  iintro !> %Φ HΦ
  iunfold EtcdGrove.errStrCell at Hy
  rw [method_unfold]
  wp_auto
  iexact HΦ

/-- The context's two descriptions, exactly. -/
theorem ctxDescP_of_init [_root_.Perennial.context.Assumptions] (P : GoString → Prop)
    (hP : P go!"context canceled" ∧ P go!"context deadline exceeded") :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢ ctxDescP P := by
  iintro #Pc
  iunfold ctxDescP
  iintro !> %e #He
  ihave Hci : (_root_.Perennial.context.isInit : IProp GF) $$ []
  · iapply _root_.Perennial.context.isInit_access $$ Pc
  iNamed Hci
  icases He with (#He | #He)
  · icases HCanceledCell with ⟨%x, #Hx, #Hs⟩
    icombine He Hx gives %Heq
    subst Heq
    iexists go!"context canceled"
    isplitl []
    · iapply descIs_of_cell x
      iunfold EtcdGrove.errStrCell; iexact Hs
    · ipureintro; exact hP.1
  · icombine He HDeadlineExceededTy gives %Heq
    subst Heq
    iexists go!"context deadline exceeded"
    isplitl []
    · iapply go_etcd_io.etcd.cache.v3.descIs_deadlineZero
    · ipureintro; exact hP.2

/-- **The description `m` of what `togRPCError` made of `e` tells `e`** (persistent), at the three texts: a denial's is
`auth.ErrPermissionDenied`'s only, an empty user's `auth.ErrUserEmpty`'s (`util.go:78,85`), and the no-space one
`errors.ErrNoSpace`'s (#89). -/
def permDescOf (e : GoInterface) (m : GoString) : IProp GF :=
  iprop((⌜m = go_etcd_io.etcd.cache.v3.permissionDeniedDesc⌝ → auth.authErrOf .permissionDenied e) ∗
    (⌜m = go_etcd_io.etcd.cache.v3.userEmptyDesc⌝ → auth.authErrOf .userEmpty e) ∗
    (⌜m = go_etcd_io.etcd.cache.v3.noSpaceDesc⌝ → txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace e))

instance permDescOf_persistent (e : GoInterface) (m : GoString) : Persistent (permDescOf (GF := GF) e m) := by
  unfold permDescOf txn.errVarIs; infer_instance

/-- Another description says nothing. -/
theorem permDescOf_other (e : GoInterface) (m : GoString) (h : m ∉ soloErrDescs) :
    ⊢ permDescOf (GF := GF) e m := by
  unfold permDescOf
  isplitr
  · iintro %hm; subst hm; exact absurd (by simp [soloErrDescs, authnNeverDescs]) h
  isplitr
  · iintro %hm; subst hm; exact absurd (by simp [soloErrDescs, authnNeverDescs]) h
  · iintro %hm; subst hm; exact absurd (by simp [soloErrDescs, authnNeverDescs]) h

/-- The map's entry at the key `e` (`grpcErrMapAuthOk`'s three clauses). -/
theorem permDescOf_of_key (e : GoInterface) (m : GoString) (hne : e ≠ GoInterface.nil) :
    (⌜m = go_etcd_io.etcd.cache.v3.permissionDeniedDesc⌝ →
        globalAddr go_etcd_io.etcd.server.v3.auth.ErrPermissionDenied ↦□ e : IProp GF) ⊢
      (⌜m = go_etcd_io.etcd.cache.v3.userEmptyDesc⌝ →
        globalAddr go_etcd_io.etcd.server.v3.auth.ErrUserEmpty ↦□ e : IProp GF) -∗
      (⌜m = go_etcd_io.etcd.cache.v3.noSpaceDesc⌝ →
        globalAddr go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoSpace ↦□ e : IProp GF) -∗ permDescOf e m := by
  obtain ⟨ei, rfl⟩ : ∃ ei, e = GoInterface.ok ei := by
    cases e with
    | nil => exact absurd rfl hne
    | ok ei => exact ⟨ei, rfl⟩
  unfold permDescOf auth.authErrOf txn.errVarIs
  simp only [auth.AuthErr.var]
  iintro #H1 #H2 #H3
  isplitl []
  · iintro %h; ihave #H := H1 $$ %h; iexists ei; iframe H; ipureintro; rfl
  isplitl []
  · iintro %h; ihave #H := H2 $$ %h; iexists ei; iframe H; ipureintro; rfl
  · iintro %h; ihave #H := H3 $$ %h; iexists ei; iframe H; ipureintro; rfl

theorem permDenied_ne_userEmpty (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.authErrOf .permissionDenied e -∗ auth.authErrOf .userEmpty e -∗ False :=
  authErrOf_apart .permissionDenied .userEmpty go!"auth: permission denied" go!"auth: user name is empty"
    (by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs])
    (by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide) e

theorem permDenied_ne_oldRevision (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.authErrOf .permissionDenied e -∗ auth.authErrOf .authOldRevision e -∗ False :=
  authErrOf_apart .permissionDenied .authOldRevision go!"auth: permission denied" go!"auth: revision in header is old"
    (by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs])
    (by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide) e

theorem permDenied_ne_invalidToken (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.authErrOf .permissionDenied e -∗ auth.authErrOf .invalidAuthToken e -∗ False :=
  authErrOf_apart .permissionDenied .invalidAuthToken go!"auth: permission denied" go!"auth: invalid auth token"
    (by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs])
    (by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide) e

theorem userEmpty_ne_oldRevision (e : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      auth.authErrOf .userEmpty e -∗ auth.authErrOf .authOldRevision e -∗ False :=
  authErrOf_apart .userEmpty .authOldRevision go!"auth: user name is empty" go!"auth: revision in header is old"
    (by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs])
    (by simp [auth.AuthErr.var, go_etcd_io.etcd.server.v3.auth.authErrMsgs]) (by decide) e

/-! ### The server's reasons give them -/

/-- **`Put`'s reason, by the description of the gRPC error** (`putWhy`): with auth on and no lease. -/
theorem putRefusedD_of_why (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (tok : Option GoString) (o : OpFull)
    (L₁ : List EntryModel) (e : GoInterface) (m : GoString) (hl : o.leaseID = W64 0) (hon : ρ.kv.au = true) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      putWhy s E ρ tok o L₁ e -∗ permDescOf e m -∗ putRefusedD (srvTLSId s) E.authMode ρ tok o L₁ m := by
  have hpr : ∀ hm : apply.HeaderModel, reqPerms (apply.withHeader (irrPut o) hm) = apply.putPerms o := fun hm => by
    rw [reqPerms_withHeader]; unfold reqPerms; rw [irrPut_kind o]; rfl
  unfold putWhy permRejAt permDescOf putRefusedD
  simp only [hpr]
  iintro #Pa #Hw ⟨#Hd, #Hu, -⟩
  isplitl []
  · iintro %hm
    ihave #He := Hd $$ %hm
    ihave ⟨%hm', %L, #Hb, #HL, %Hpre, %Hen, #Hr⟩ := Hw $$ %(And.intro hl hon) []
    · unfold permErrIs; iright; iexact He
    icases Hr with (⟨#H, -⟩ | ⟨#H, -⟩ | ⟨-, %Hr⟩)
    · iexfalso; iapply permDenied_ne_userEmpty e $$ Pa He H
    · iexfalso; iapply permDenied_ne_oldRevision e $$ Pa He H
    obtain ⟨h0, hrv, p, hp, hu⟩ := Hr
    iexists ⟨hm'.username, hm'.authRevision⟩, L
    iframe HL
    isplitl []
    · unfold hdrBoundM
      icases Hb with (%h | #Hb)
      · exact absurd (by show uint.nat hm'.authRevision = 0; rw [h.2]; rfl) h0
      · iexact Hb
    ipureintro
    exact ⟨Hpre, Hen, h0, hrv, p, hp, fun u h => ⟨(hu u h).1, fun u' h' => (hu u' h').2⟩⟩
  · iintro %hm
    ihave #He := Hu $$ %hm
    ihave ⟨%hm', %L, -, #HL, %Hpre, %Hen, -⟩ := Hw $$ %(And.intro hl hon) []
    · unfold permErrIs; ileft; iexact He
    iexists L
    iframe HL
    ipureintro; exact ⟨Hpre, Hen⟩

/-- **`Range`'s reason, by the description of the gRPC error** (`rangeRefuseWhy`). -/
theorem rangeRefusedD_of_why (s : Loc) (M : auth.AuthMode) (γr : ReadNames) (c : w64) (n : Nat) (tok : Option GoString)
    (o : OpFull) (e : GoInterface) (d : GoString) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ⊢
      rangeRefuseWhy s M γr c n tok o e -∗ permDescOf e d -∗ rangeRefusedD (srvTLSId s) M γr c n tok o d := by
  cases M with
  | offN _ => unfold rangeRefusedD; iintro - - -; itrivial
  | any => unfold rangeRefusedD; iintro - - -; itrivial
  | on γa =>
  unfold rangeRefuseWhy permDescOf rangeRefusedD rangeWhy
  iintro #Pa #Hw ⟨#Hd, #Hu, -⟩
  isplitl []
  · iintro %hm
    ihave #He := Hd $$ %hm
    ihave ⟨%m, %hnm, #Hp, #Hf, #Hy⟩ := Hw $$ []
    · unfold permErrIs; iright; iexact He
    ihave #Hrq : iprop(□ (reqSideWhy (.on γa) m tok e -∗ False)) $$ []
    · iintro !> #H
      iunfold reqSideWhy at H
      icases H with ⟨-, (⟨#H, -⟩ | ⟨#H, -⟩)⟩
      · iapply permDenied_ne_userEmpty e $$ Pa He H
      · iapply permDenied_ne_invalidToken e $$ Pa He H
    icases Hy with (#H | ⟨%info, %re, %hre, #Hy⟩ | #H)
    · iexfalso; iapply Hrq $$ H
    rotate_left
    · iexfalso; iunfold oldRevWhy at H; icases H with ⟨#H, -⟩
      iapply permDenied_ne_oldRevision e $$ Pa He H
    subst hre
    iunfold permWhy at Hy
    icases Hy with (#H | ⟨#Hb, #Hy⟩)
    · iexfalso; iapply Hrq $$ H
    iunfold auth.permRefusalFrom at Hy
    icases Hy with ⟨⟨%je, %se, #Hje, %he⟩, (⟨#H, -⟩ | ⟨#H, -⟩ | ⟨-, %j, %ju, %jc, %sr, %su, %sc, #Hj, #Hju, #Hjc, %Hr⟩)⟩
    · iexfalso; iapply permDenied_ne_userEmpty e $$ Pa He H
    · iexfalso; iapply permDenied_ne_oldRevision e $$ Pa He H
    obtain ⟨h1, h2, h3, h0, hrv, hu⟩ := Hr
    iexists m, info, je, j, ju, jc, se, sr, su, sc
    iframe Hp Hf Hje Hj Hju Hjc
    isplitl []
    · icases Hb with (⟨%h, -⟩ | #Hb)
      · exact absurd (by rw [h.2]; rfl) h0
      · iexact Hb
    ipureintro
    exact ⟨hnm, he, h1, h2, h3, h0, hrv, _, List.mem_singleton_self _, hu⟩
  · iintro %hm
    ihave #He := Hu $$ %hm
    ihave ⟨%m, %hnm, #Hp, #Hf, #Hy⟩ := Hw $$ []
    · unfold permErrIs; ileft; iexact He
    ihave #Hrq : iprop(□ (reqSideWhy (.on γa) m tok e -∗
        ∃ (j : Nat) (st : auth.AuthState), auth.authStateAt γa j st ∗ ⌜m ≤ j ∧ st.enabled = true⌝)) $$ []
    · iintro !> #H
      iunfold reqSideWhy, auth.enabledVerdictFrom at H
      icases H with ⟨⟨%j, %st, #Hj, %h⟩, -⟩
      iexists j, st
      iframe Hj
      ipureintro; exact ⟨h.1, h.2.symm⟩
    ihave #Hst : iprop(∃ (j : Nat) (st : auth.AuthState), auth.authStateAt γa j st ∗ ⌜m ≤ j ∧ st.enabled = true⌝) $$ []
    · icases Hy with (#H | ⟨%info, %re, %hre, #Hy⟩ | #H)
      · iapply Hrq $$ H
      · iunfold permWhy at Hy
        icases Hy with (#H | ⟨-, #Hy⟩)
        · iapply Hrq $$ H
        iunfold auth.permRefusalFrom at Hy
        icases Hy with ⟨#H, -⟩
        iexact H
      · iexfalso; iunfold oldRevWhy at H; icases H with ⟨#H, -⟩
        iapply userEmpty_ne_oldRevision e $$ Pa He H
    icases Hst with ⟨%j, %st, #Hj, %h⟩
    iexists m, j, st
    iframe Hp Hf Hj
    ipureintro; exact ⟨hnm, h⟩

end defs

/-! ### Monotone in the TLS fact -/

section mono
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

theorem putRefusedD_mono (T1 T2 : IProp GF) (M : auth.AuthMode) (ρ : ReqNames) (tok : Option GoString) (o : OpFull)
    (L₁ : List EntryModel) (d : GoString) :
    iprop(□ (T1 -∗ T2)) ∗ putRefusedD T1 M ρ tok o L₁ d ⊢ putRefusedD T2 M ρ tok o L₁ d := by
  unfold putRefusedD
  iintro ⟨#HT, Hd, Hu⟩
  isplitl [Hd]
  rotate_left
  · iexact Hu
  iintro %h
  ihave ⟨%info, %L, Hb, Hr⟩ := Hd $$ %h
  iexists info, L
  iframe Hr
  iapply principalBound_mono T1 T2
  iframe HT Hb

theorem rangeRefusedD_mono (T1 T2 : IProp GF) (M : auth.AuthMode) (γr : ReadNames) (c : w64) (n : Nat)
    (tok : Option GoString) (o : OpFull) (d : GoString) :
    iprop(□ (T1 -∗ T2)) ∗ rangeRefusedD T1 M γr c n tok o d ⊢ rangeRefusedD T2 M γr c n tok o d := by
  cases M with
  | offN _ => unfold rangeRefusedD; iintro -; itrivial
  | any => unfold rangeRefusedD; iintro -; itrivial
  | on γa =>
  unfold rangeRefusedD
  iintro ⟨#HT, Hd, Hu⟩
  isplitl [Hd]
  rotate_left
  · iexact Hu
  iintro %h
  ihave ⟨%m, %info, %je, %j, %ju, %jc, %se, %sr, %su, %sc, Hp, Hf, Hb, Hr⟩ := Hd $$ %h
  iexists m, info, je, j, ju, jc, se, sr, su, sc
  iframe Hp Hf Hr
  iapply principalBound_mono T1 T2
  iframe HT Hb

end mono

end v3rpc
end EtcdGrove
end Perennial
