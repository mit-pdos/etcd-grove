/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/leasehttp/TimeToLiveHTTP.lean` (T5(b) of
`notes/ttlhttp-plan.md`, 2026-12-05). Lean-first. The request marshalled (`proto.MarshalPb.spec`, its
`LeaseInternalRequest` frozen level by level), built (`bytes.NewReader`, `http.NewRequest`, `Header.Set`,
`WithContext`), sent by `leasehttp`'s client (`leasehttp.ClientDo.spec`, at the network whose every host
speaks the host's protocol `P`), its reply read (`readResponse.spec`) and decoded (`proto.UnmarshalPb.spec`:
a `200` at `/leases/internal` is decodable, `ttlProtoOk`). Its errors: `ErrLeaseNotFound` (`404`), or
apart from it (`notLeaseNotFound`: net/http's through `transportErr_notLeaseNotFound`, the package's own
`*errors.errorString`s through their message cells, `errStr_notLeaseNotFound`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.TimeToLiveHTTP
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.ClientDo
public import Spec.go_etcd_io.etcd.server.v3.lease.leasehttp.readResponse
public import Spec.google_golang_org.protobuf.proto.UnmarshalPb
public import Spec.google_golang_org.protobuf.proto.MarshalPb
public import Spec.bytes.NewReader
public import Spec.fmt.ErrorfPlain
public import Proof.google_golang_org.protobuf.proto.PbCodecOk
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalRequest
public import Proof.go_etcd_io.etcd.server.v3.lease.leasepb.PbLeaseInternalResponse
public import Proof.errors.NewVarCell

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease.leasehttp

/-- **The request `TimeToLiveHTTP` sends**, of body `bs`: `POST host/leases/internal`, its one header
`Content-Type: application/protobuf`. -/
abbrev leasehttp.ttlHReq (host : GoString) (bs : List w8) : http.HReq :=
  ⟨go!"POST", host, leaseInternalPath, http.hdrSet [] go!"Content-Type" go!"application/protobuf", bs⟩

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

/-- **An `*errors.errorString` of a message other than `"lease not found"` is not
`lease.ErrLeaseNotFound`**, as `errors.Is` sees it: a leaf with no `Is` method, apart from
`ErrLeaseNotFound`'s error (their message cells differ). -/
theorem leasehttp.errStr_notLeaseNotFound (x : Loc) (msg : GoString)
    (hm : msg ≠ go!"lease not found") :
    EtcdGrove.errVarCell (GF := GF) go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound
        go!"lease not found" ⊢
      errStrCell x msg -∗
      leasehttp.notLeaseNotFound
        (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x) := by
  iintro #Hc #Hx
  unfold leasehttp.notLeaseNotFound
  iintro !> %e #He
  iunfold EtcdGrove.errVarCell at Hc
  icases Hc with ⟨%y, #Hy, #Hyc⟩
  icombine He Hy gives %heq
  ihave %hne := errStrCell_ne x y msg _ hm $$ Hx Hyc
  have hl := EtcdGrove.errorString_leaf x
  unfold errors.noMatchTree
  iexists (· = interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x),
    (fun _ => False)
  isplitr
  · iapply _root_.Perennial.errors.errorIsTree_leaf _ _ _ hl.2.1 hl.2.2
  isplitr
  · ipureintro
    refine ⟨rfl, _root_.Perennial.errors.treeTyped_pointer _ _ hl.1, ?_⟩
    intro ii hii
    refine ⟨?_, id⟩
    rw [hii, heq]
    intro h
    injection h with h
    injection h with _ hv
    exact hne (go.intoVal_inj (V := Loc) hv)
  · iintro !> %ii %_
    itrivial

/-- **The time-to-live request, frozen** (`&pb.LeaseTimeToLiveRequest{ID: id, Keys: keys}`, its unknown
fields nil). -/
theorem leasehttp.ttlReq_freeze (l : Loc)
    (v : go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest) (E : CoPset)
    (hU : v.unknownFields' = slice.nil) :
    (l ↦ v : IProp GF) ⊢ |={E}=> EtcdPb.leaseTTLReqRoC l ⟨v.ID', v.Keys', []⟩ := by
  iintro Hl
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨state, ID, Keys, unknownFields, sizeCache, -⟩
  rw [hU]
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc go_etcd_io.etcd.api.v3.etcdserverpb.LeaseTimeToLiveRequest l v.state' v.sizeCache'
    slice.nil [] E (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ ID with #ID
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Keys with #Keys
  imodintro
  unfold EtcdPb.leaseTTLReqRoC EtcdPb.leaseTTLReqCells EtcdPb.leaseTTLReqFields
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · isplitr
    · iexact ID
    · iexact Keys
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

/-- **The internal request, frozen** (`&leasepb.LeaseInternalRequest{LeaseTimeToLiveRequest: ...}`, its
time-to-live request frozen first): `proto.Marshal`'s argument. -/
theorem leasehttp.intReq_freeze (l p : Loc) (o : EtcdPb.LeaseTTLReqC)
    (v : go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest) (E : CoPset)
    (hP : v.LeaseTimeToLiveRequest' = p) (hU : v.unknownFields' = slice.nil) :
    (l ↦ v ∗ EtcdPb.leaseTTLReqRoC p o : IProp GF) ⊢
      |={E}=> EtcdPb.leaseIntReqRoC l ⟨some o, []⟩ := by
  iintro ⟨Hl, #Ho⟩
  ihave %Hnn := typedPointsto_not_null $$ Hl
  icases typedPointsto_split _ _ _ $$ Hl with Hl
  simp only [TypedPointsto.typedPointstoDef]
  icases Hl with ⟨state, LTR, unknownFields, sizeCache, -⟩
  rw [hU]
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc go_etcd_io.etcd.server.v3.lease.leasepb.LeaseInternalRequest l v.state' v.sizeCache'
    slice.nil [] E (ufWire_nil _) $$ [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ LTR with #LTR
  imodintro
  unfold EtcdPb.leaseIntReqRoC EtcdPb.leaseIntReqSubs
  isplitr
  · ipureintro; exact Hnn
  isplitr
  · iexists v.LeaseTimeToLiveRequest'
    iframe LTR
    rw [hP]; simp only [EtcdPb.optTtlReq]; iexact Ho
  isplitr
  · iexact Hpb
  ipureintro; exact ufWire_nil _

/-- The internal request: a few varints (`proto.Marshal`'s bound). -/
theorem leasehttp.intReq_size (i : w64) (k : Bool) :
    EtcdPb.leaseIntReqSize ⟨some ⟨i, k, []⟩, []⟩ < 2 ^ 48 := by
  have hv : varintSize (uint.nat i) ≤ 10 := by
    have h1 : uint.nat i < 2 ^ 64 := by unfold uint.nat; word
    have := varintSize_le_of_lt128 9 (uint.nat i) (Nat.lt_of_lt_of_le h1 (by decide))
    omega
  have hin : EtcdPb.leaseTTLReqSize ⟨i, k, []⟩ ≤ 13 := by
    unfold EtcdPb.leaseTTLReqSize
    simp only [List.length_nil]
    split <;> split <;> omega
  have hs : varintSize (EtcdPb.leaseTTLReqSize ⟨i, k, []⟩) ≤ 1 :=
    varintSize_le_of_lt128 0 _ (Nat.lt_of_le_of_lt hin (by decide))
  unfold EtcdPb.leaseIntReqSize
  simp only [Option.map_some, EtcdPb.optLenSize, List.length_nil]
  omega

end lemmas

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.leasehttp.Assumptions]

theorem leasehttp.TimeToLiveHTTP.wp_proof
    (hMar : proto.MarshalPb.spec (GF := GF) (hG := hG))
    (hUnm : proto.UnmarshalPb.spec (GF := GF) (hG := hG))
    (hKIq : PbCodecOk (EtcdPb.pbLeaseIntReqC (GF := GF)))
    (hKIp : PbCodecOk (EtcdPb.pbLeaseIntRespC (GF := GF)))
    (hNR : bytes.NewReader.spec (GF := GF) (hG := hG))
    (hNewRequest : http.NewRequest_spec (GF := GF))
    (hSet : http.HeaderSetPtr_spec (GF := GF))
    (hWithContext : http.WithContext_spec (GF := GF))
    (hDo : leasehttp.ClientDo.spec (GF := GF) (hG := hG))
    (hRR : leasehttp.readResponse.spec (GF := GF) (hG := hG))
    (hErrorf : fmt.ErrorfPlain.spec (GF := GF) (hG := hG)) :
    leasehttp.TimeToLiveHTTP.spec (GF := GF) (hG := hG) := by
  intro ctx cd id keys url host rt P hurl hhost hlp httl
  wp_start as ⟨#Hde, #Hnc, #Hcc, #Hrt, #Hpa⟩
  wp_auto
  wp_apply wp_alloc as %lq Hlq
  -- `proto.Marshal(&leasepb.LeaseInternalRequest{...})`: the request frozen, level by level
  imod leasehttp.ttlReq_freeze _ _ ⊤ rfl $$ «$v0» with #Hto
  imod leasehttp.intReq_freeze _ _ _ _ ⊤ rfl rfl $$ [$Hlq $Hto] with #Hro
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  have hM := hMar EtcdPb.pbLeaseIntReqC hKIq lq ⟨some ⟨id, keys, []⟩, []⟩ trivial
    (leasehttp.intReq_size id keys)
  simp only [EtcdPb.pbLeaseIntReqC_ty, EtcdPb.pbLeaseIntReqC_roC] at hM
  wp_apply hM $$ [] as %d ⟨Hd, -, -⟩
  · iframe #
  try wp_auto
  -- `http.NewRequest("POST", url, bytes.NewReader(lreq))`
  ihave #Hbytes : isPkgInit (PROP := IProp GF) pkg_id.bytes $$ []
  · iPkgInit
  wp_apply hNR d _ (DFrac.own 1) $$ [$Hd] as %lr Hlr
  try wp_auto
  wp_apply (hNewRequest go!"POST" url
      (interface.mkOk (go.GoType.PointerType _root_.Perennial.bytes.Reader.ty) #lr)
      (.fixed (pbEncC (EtcdPb.pbLeaseIntReqC (GF := GF)) ⟨some ⟨id, keys, []⟩, []⟩)) host
      leaseInternalPath hurl hhost (by unfold leaseInternalPath; decide) (Or.inl rfl))
    $$ [Hlr] as %req ⟨Hreq, Hstr⟩
  · rw [http.bodyHas_fixed]
    unfold http.readerHas
    iright; iright
    iexists lr
    iframe Hlr
    ipureintro; rfl
  try wp_auto
  -- `req.Header.Set("Content-Type", "application/protobuf")`
  iunfold http.reqOwn at Hreq
  icases Hreq with ⟨%hm, #Hhf, Hhm, Hrest, %Hcan0⟩
  ihave #Phttp : isPkgInit (PROP := IProp GF) pkg_id.net.http $$ []
  · iPkgInit
  wp_apply (hSet _ hm _ _ _) $$ [Hhm] as Hhm
  · iframe; iframe #
  try wp_auto
  ihave Hreq : http.reqOwn req (leasehttp.ttlHReq host
      (pbEncC (EtcdPb.pbLeaseIntReqC (GF := GF)) ⟨some ⟨id, keys, []⟩, []⟩)) $$ [Hhm Hrest]
  · iunfold http.reqOwn
    iexists hm
    simp only [http.reqRest, http.Body.bytes]
    isplitr
    · iexact Hhf
    isplitl [Hhm]
    · iexact Hhm
    isplitl [Hrest]
    · iexact Hrest
    · ipureintro; exact http.hdrsCanon_hdrSet _ _ _ http.hdrsCanon_nil (by decide)
  -- `req = req.WithContext(ctx)`
  wp_apply hWithContext req _ (.fixed _) ctx $$ [$Hreq $Hstr] as %req' ⟨Hreq, Hstr, #Hrctx⟩
  try wp_auto
  try wp_func_lits
  try wp_auto
  -- the client: `clientAt`, its `CheckRedirect` etcd's (`redirLastOk`)
  ihave #Hhi := net.http.httpInit_access $$ Phttp
  iunfold net.http.httpInit at Hhi
  iunfold EtcdGrove.errorsNewVar at Hhi
  icases Hhi with ⟨%xu, #Hxu, -⟩
  ipersist «$r0»
  ihave #Hcl : (∃ cr, http.clientAt «$r0_ptr» rt (W64 0) cr ∗ http.redirLastOk cr : IProp GF) $$ []
  · iexists _
    isplitl
    · iunfold http.clientAt
      rw [show (W64 0 : w64) = 0 from rfl,
        show (zero_val _root_.Perennial.net.http.CookieJar : GoInterface) = GoInterface.nil from rfl]
      iexact «$r0»
    · iunfold http.redirLastOk
      imodintro
      iintro %r %via %Φr HΦr
      wp_auto
      iapply HΦr
      iexact Hxu
  icases Hcl with ⟨%cr, #Hcli, #Hredir⟩
  -- the package facts: `ErrLeaseNotFound` (its leaf and its message cell), `ErrLeaseHTTPTimeout`'s cell
  ihave #Plz : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
  · iPkgInit
  ihave Hli : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Plz
  icases Hli with ⟨#HNF, -, -, -, -, -, -, #CLNF, -⟩
  ihave Hlh : (go_etcd_io.etcd.server.v3.lease.leasehttp.leasehttpInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hlh with ⟨-, -, -, -, #HTO⟩
  -- `cc.Do(req)`: at the network whose every host speaks `P`, with a fresh ticket
  iunfold transport.peerRtOk at Hrt
  icases Hrt with ⟨%Hrteq, #Hrtall⟩
  obtain ⟨t, Hrteq⟩ := Hrteq
  subst Hrteq
  ihave #Hrtk := Hrtall $$ %(⟨fun _ => P⟩ : http.HttpNet GF)
  ihave #Hpa0 := Hpa
  iunfold http.httpProtoAt at Hpa0
  icases Hpa0 with ⟨#Hg, -⟩
  iunfold http.httpProtoAtG at Hg
  icases Hg with ⟨%Hok, -⟩
  ihave Htk0 := http.reqTicket_alloc (GF := GF)
  imod Htk0 with ⟨%γk, Htk⟩
  have hpath : leasePath (leasehttp.ttlHReq host
      (pbEncC (EtcdPb.pbLeaseIntReqC (GF := GF)) ⟨some ⟨id, keys, []⟩, []⟩)) := Or.inr rfl
  -- (lease 7(b)) its body has the time-to-live request set, what a names-only `POST /leases/internal` carries
  have hbody : leaseTTLReqOk (pbEncC (EtcdPb.pbLeaseIntReqC (GF := GF)) ⟨some ⟨id, keys, []⟩, []⟩) :=
    ⟨⟨some ⟨id, keys, []⟩, []⟩, rfl, ⟨ufWire_nil _, fun h hh => by cases hh; exact ufWire_nil _⟩, rfl⟩
  have hnames : http.namesOnlyReq (leasehttp.ttlHReq host
      (pbEncC (EtcdPb.pbLeaseIntReqC (GF := GF)) ⟨some ⟨id, keys, []⟩, []⟩)) := by
    refine ⟨Or.inl rfl, ?_, fun _ => hbody, ?_⟩
    · show ∀ kv ∈ http.hdrSet [] go!"Content-Type" go!"application/protobuf", kv.1 ∈ http.namesOnlyHdrKeys
      decide
    · show ¬ go!"/members/promote/" <+: leaseInternalPath
      unfold leaseInternalPath; decide
  have hstr := (hlp _ hpath).1
  ihave #Hpreq : P.req (leasehttp.ttlHReq host
      (pbEncC (EtcdPb.pbLeaseIntReqC (GF := GF)) ⟨some ⟨id, keys, []⟩, []⟩)) γk $$ []
  · iapply (Hok.2 _ hnames).2 γk
  wp_apply (hDo ⟨fun _ => P⟩ «$r0_ptr» _
      ⟨go.GoType.PointerType _root_.Perennial.net.http.Transport.ty, #t⟩ cr req' (leasehttp.ttlHReq host
      (pbEncC (EtcdPb.pbLeaseIntReqC (GF := GF)) ⟨some ⟨id, keys, []⟩, []⟩)) γk
      (pbEncC (EtcdPb.pbLeaseIntReqC (GF := GF)) ⟨some ⟨id, keys, []⟩, []⟩) ctx cd rfl rfl)
    $$ [Hreq Hstr Htk] as %resp %err Hres
  · iframe Hcli Hredir Hrtk Htk
    isplitl [Hreq Hstr]
    · iunfold leasehttp.doReq
      iframe Hreq Hstr Hrctx Hde Hnc Hcc
    isplitr
    · ipureintro; exact hstr
    isplitr
    · iexact Hpa
    · imodintro; iexact Hpreq
  iunfold leasehttp.doResp at Hres
  icases Hres with (⟨%Herr, #HerrS, #Hte⟩ | ⟨%Hnil, %st, %rd, #Hra, #Hrw, Hrr, #Hrc, #Hre⟩)
  · -- `Do` failed: its error, net/http's
    cases err with
    | nil => exact absurd rfl Herr
    | ok ei =>
      wp_auto
      iapply HΦ
      iright; iright
      isplitr
      · ipureintro; exact ⟨rfl, Herr⟩
      iapply leasehttp.transportErr_notLeaseNotFound ctx cd
      iframe #
  subst Hnil
  wp_auto
  -- `b, err = readResponse(resp)`
  wp_apply (hRR ⟨fun _ => P⟩ resp st rd _ (leasehttp.ttlHReq host
      (pbEncC (EtcdPb.pbLeaseIntReqC (GF := GF)) ⟨some ⟨id, keys, []⟩, []⟩)) γk
      (show go!"POST" ≠ go!"HEAD" by decide) (show go!"POST" ≠ go!"CONNECT" by decide)) $$ [Hrr] as %b %rerr Hrres
  · iframe Hra Hrr
  icases Hrres with (⟨%Hrerr, %bs, Hb, %Hblen, #Hw⟩ | ⟨%Hrerr, #HrS, #HrE⟩ |
    ⟨%x, %msg, %Hx, #Hxc, #HxM⟩)
  rotate_left
  · -- the body's read failed: net/http's error
    cases rerr with
    | nil => exact absurd rfl Hrerr
    | ok ei =>
      wp_auto
      iapply HΦ
      iright; iright
      isplitr
      · ipureintro; exact ⟨rfl, Hrerr⟩
      ihave #Hte := Hre $$ HrE
      iapply leasehttp.transportErr_notLeaseNotFound ctx cd
      iframe #
  · -- too long a body: `readResponse`'s own error
    obtain ⟨Hx, Hpfx⟩ := Hx
    subst Hx
    wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact ⟨rfl, nofun⟩
    iapply leasehttp.errStr_notLeaseNotFound x msg
      (fun h => by subst h; exact absurd Hpfx (by decide)) $$ CLNF Hxc
  -- the reply read whole: its status
  subst Hrerr
  iunfold http.respAt at Hra
  icases Hra with ⟨#HSC, -, -, -⟩
  wp_auto
  wp_if_destruct
  · -- `408`: `ErrLeaseHTTPTimeout`
    iunfold EtcdGrove.errVarCell at HTO
    icases HTO with ⟨%xt, #Hxt, #Hxtc⟩
    wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact ⟨rfl, nofun⟩
    iapply leasehttp.errStr_notLeaseNotFound xt _ (by decide) $$ CLNF Hxtc
  try wp_auto
  wp_if_destruct
  · -- `404`: the lessor's `ErrLeaseNotFound`
    ihave #Hv : errVarLeaf (GF := GF) go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound $$ []
    · iunfold go_etcd_io.etcd.server.v3.lease.leaseErrVar at HNF
      iunfold errVarLeaf; iunfold errLeaf; iunfold errMsgOk; iexact HNF
    ihave ⟨%e, #He, #Hae⟩ := errVarLeaf_get _ $$ Hv
    wp_auto
    iapply HΦ
    iright; ileft
    isplitr
    · ipureintro; exact ⟨rfl, nofun⟩
    iexact Hae
  try wp_auto
  wp_if_destruct
  rotate_left
  · -- another status: `fmt.Errorf("lease: unknown error(%s)", string(b))`
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    wp_apply wp_bytes_to_string _ _ _ $$ [Hb] as Hb
    · iframe Hb
    try wp_auto
    wp_apply wp_slice_literal (V := GoInterface)
    isplitr
    · ipureintro; rfl
    iintro %asl ⟨Hasl, -⟩
    wp_apply hErrorf _ _ _ _ (by refine ⟨_, rfl, ?_⟩; decide) $$ [Hasl]
      as %x ⟨-, %msg, #Hxc, %Hpfx, #HxM⟩
    · iframe #; iframe Hasl
      try simp only [show sint.nat (W64 (0 + 1)) = 1 by rfl, List.set_cons_succ, List.set_cons_zero]
      fmt_args_intro; simp only [fmt.argOkAt, fmt.argOk]
      isplitr
      · ileft; ipureintro
        apply fmt.argWf_of_argsWf
        exact .cons_string _ _ .nil
      itrivial
    try wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact ⟨rfl, nofun⟩
    iapply leasehttp.errStr_notLeaseNotFound x msg
      (fun h => by subst h; exact absurd Hpfx (by decide)) $$ CLNF Hxc
  -- a `200`: its body decodable (`ttlProtoOk`), so `proto.Unmarshal` gives it back
  ihave %Hbody := httl (leasehttp.ttlHReq host
      (pbEncC (EtcdPb.pbLeaseIntReqC (GF := GF)) ⟨some ⟨id, keys, []⟩, []⟩)) γk bs rfl rfl $$ Hw
  obtain ⟨c, hbs, hufv, t, h, ht, hh⟩ := Hbody
  have hcv : (EtcdPb.pbLeaseIntRespC (GF := GF)).data.ufValid c :=
    (EtcdPb.pbLeaseIntRespC_ufValid c).2 hufv
  have hU := hUnm EtcdPb.pbLeaseIntRespC hKIp b bs (DFrac.own 1) «$r0_ptr»
  simp only [EtcdPb.pbLeaseIntRespC_ty, EtcdPb.pbLeaseIntRespC_blank] at hU
  wp_apply hU $$ [$Hb $«$r0»] as %uerr ⟨-, %Hun, Hdec⟩
  have huerr : uerr = GoInterface.nil := Hun ⟨c, trivial, hcv, hbs⟩
  subst huerr
  ihave ⟨%c', Hc, %Hc'⟩ := Hdec $$ %rfl
  have hc' : c' = c := Hc'.2.2.2 c trivial hcv hbs
  subst c'
  try wp_auto
  -- `lresp.LeaseTimeToLiveResponse.ID`: the decoded time-to-live response's
  iunfold EtcdPb.leaseIntRespOwnC at Hc
  iunfold EtcdPb.leaseIntRespOwnP at Hc
  icases Hc with ⟨%sc, %ph, %rv, Hq, %Hqv, #Hopt, Huf⟩
  obtain ⟨Hph, Hsc, Huf0⟩ := Hqv
  subst Hph
  ihave #Hopt1 : EtcdPb.optTtlResp (GF := GF) rv.LeaseTimeToLiveResponse' (some t) $$ []
  · rw [← ht]; iexact Hopt
  iunfold EtcdPb.optTtlResp at Hopt1
  iunfold EtcdPb.leaseTTLRespRoC at Hopt1
  icases Hopt1 with ⟨-, #Hsubs, -, -⟩
  iunfold EtcdPb.leaseTTLRespSubs at Hsubs
  icases Hsubs with ⟨%hph, %ks, %ss, -, #HID, -⟩
  ihave %Hnn := typedPointsto_not_null $$ Hq
  iStructNamed Hq
  try wp_auto
  wp_if_destruct
  · -- its `ID` is `id`: the reply
    ihave Hq : «$r0_ptr» ↦ rv $$ [state LeaseTimeToLiveResponse unknownFields sizeCache]
    · iapply typedPointsto_combine _ _ _ Hnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    try wp_auto
    iapply HΦ
    ileft
    isplitr
    · ipureintro; rfl
    iexists c
    isplitl
    · iunfold EtcdPb.leaseIntRespOwnC
      iexists sc, rv.LeaseTimeToLiveResponse'
      iunfold EtcdPb.leaseIntRespOwnP
      iexists rv
      iframe Hq Huf Hopt
      ipureintro; exact ⟨rfl, Hsc, Huf0⟩
    · ipureintro; exact ⟨hufv, t, h, ht, hh, rfl⟩
  · -- another `ID`: `fmt.Errorf("lease: TTL id mismatch")`
    ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
    · iPkgInit
    wp_apply hErrorf _ slice.nil [] (DFrac.own 1) (by refine ⟨_, rfl, ?_⟩; decide) $$ []
      as %x ⟨-, %msg, #Hxc, %Hpfx, #HxM⟩
    · iframe #
      isplitr
      · iapply ownSlice_nil
      fmt_args_intro
      try itrivial
    try wp_auto
    iapply HΦ
    iright; iright
    isplitr
    · ipureintro; exact ⟨rfl, nofun⟩
    iapply leasehttp.errStr_notLeaseNotFound x msg
      (fun h => by subst h; exact absurd Hpfx (by decide)) $$ CLNF Hxc

end proof

end EtcdGrove
end Perennial
