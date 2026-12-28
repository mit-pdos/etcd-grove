/-
Lean-first (no Rocq counterpart).

# `kvServer.RangeStream` is a server-streaming method (#101 item 7, the method contract)

`rs_ssMethodOk`: on the wrapped server end of the `*kvServer` `p` (`srvStreamIs`), `kvServer.RangeStream`
(its spec taken as `hRS`) meets `grpcSsMethodOk` at the slot `S := ∃ c, srvRdCall s E γr c ∗ levelTok
v3rpc.ctxErrLvl` (a read call's resources and the weak context's level-4 token, given back), the client's
content `True` and the stream specification `rangeStreamSpec` at the token of the stream's metadata: each
chunk sent holds `rangeDn` (`RangeStreamSpec.lean`, ledger 2026-12-21: the chunks so far are a prefix of the
result at one read).

The handler's cursor (`rsC`) holds the sender's token at the chunks `L` sent so far, whose key-values
are a prefix of the result at the cursor's read, and a ghost variable `g` it owns whole. The per-chunk
step sets `g` to `(|L|, c.kvs)` and keeps half of it (an update: ledger 2026-12-21, "the per-chunk step is
an update"); `Send`'s precondition (`rsPsi`) carries the other half, and `Send`'s `nil` (`rsXi`) gives it
back beside the token at `L' ++ [m]` with `m`'s key-values. The two halves agree, so `|L'| = |L|`, and
`downLb γs L` with the token at `L' ++ [m]` makes `L' = L`. A failed `Send`'s error is a `*status.Error`
(`srvSendErrTy`), which `togRPCError` takes (`v3rpc.srvErrIs_of_sendErr`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RangeStreamSpec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RangeStreamWrap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RangeStreamOut
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.StreamErr
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.InvSsHandler
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer__RangeStream
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvQuota
public import Proof.go_etcd_io.etcd.server.v3.auth.WhyDefs

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 EtcdPb
open go_etcd_io.etcd.server.v3.etcdserver.api go_etcd_io.etcd.server.v3.etcdserver

/-! ## The prefix, purely -/

/-- The cursor's prefix at the read of the next chunk (`rangeChunkOk`'s `osv`, `k`), as `rangeDn` states
it of the chunks before. -/
theorem rs_pre (o : OpFull) (sv : RangeRead) (osv : Option RangeRead) (k : Nat)
    (L : List RangeStreamRespC) (c : RangeChunkM)
    (HL : rsKvsLen L = k ∧ ∀ sv', osv = some sv' → rangeExact o sv' →
      rsKvs L = (rstream.streamKvs o sv'.st).take k)
    (hx : rangeExact o sv → (osv = none ∧ k = 0 ∨ osv = some sv) ∧ rangeChunkAt o sv k c) :
    rangeExact o sv → rsKvs L = (rstream.streamKvs o sv.st).take (rsKvsLen L) ∧
      rangeChunkAt o sv (rsKvsLen L) c := by
  intro he
  obtain ⟨hcase, hc⟩ := hx he
  rw [HL.1]
  refine ⟨?_, hc⟩
  rcases hcase with ⟨-, rfl⟩ | hs
  · have h0 : (rsKvs L).length = 0 := HL.1
    rw [List.eq_nil_of_length_eq_zero h0, List.take_zero]
  · exact HL.2 sv hs he

/-- The cursor after the chunk `c` (carried by `m`) is sent. -/
theorem rs_post (o : OpFull) (sv : RangeRead) (osv : Option RangeRead) (k : Nat)
    (L : List RangeStreamRespC) (m : RangeStreamRespC) (c : RangeChunkM)
    (HL : rsKvsLen L = k ∧ ∀ sv', osv = some sv' → rangeExact o sv' →
      rsKvs L = (rstream.streamKvs o sv'.st).take k)
    (hx : rangeExact o sv → (osv = none ∧ k = 0 ∨ osv = some sv) ∧ rangeChunkAt o sv k c)
    (hm : rsMsgKvs m = c.kvs) :
    rsKvsLen (L ++ [m]) = k + c.kvs.length ∧ ∀ sv', some sv = some sv' → rangeExact o sv' →
      rsKvs (L ++ [m]) = (rstream.streamKvs o sv'.st).take (k + c.kvs.length) := by
  refine ⟨?_, ?_⟩
  · have h1 : (rsKvs L).length = k := HL.1
    simp only [rsKvsLen, rsKvs_snoc, List.length_append, hm, h1]
  · intro sv' hs he
    cases hs
    obtain ⟨hL, hc⟩ := rs_pre o sv osv k L c HL hx he
    rw [HL.1] at hL hc
    rw [rsKvs_snoc, hm, hL]
    unfold rangeChunkAt at hc
    split at hc
    · obtain ⟨hk, -, -⟩ := hc
      rw [hk]; simp
    · obtain ⟨hk, -⟩ := hc
      rw [List.take_add, ← hk]

section method
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [pkg_pb : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]
variable [pkg_mvccpb : go_etcd_io.etcd.api.v3.mvccpb.Assumptions]
variable [pkg_cl : go_etcd_io.etcd.client.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-! ## A failed `Send`'s error -/

/-- **A failed `Send`'s error is one `togRPCError` takes** (`v3rpc.srvErrIs`): a `*status.Error`
(`srvSendErrTy`) grpc's `status` accepts matches no context error (`v3rpc.ctxNoMatch_of_statusPtr`), is a
key of the error map (`errKeyOk_ptr`) and its `Error()` returns (`statusErrOk`'s stable message). -/
theorem v3rpc.srvErrIs_of_sendErr (err : GoInterface) (hty : srvSendErrTy err) :
    isPkgInit (PROP := IProp GF) pkg_id.context ∗ go_etcd_io.etcd.cache.v3.statusErrOk err ⊢
      v3rpc.srvErrIs err := by
  obtain ⟨l, rfl⟩ := hty
  iintro ⟨#Hpc, #Hs⟩
  ihave #HN : (v3rpc.ctxNoMatch (interface.mkOk
      (go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty) #l) : IProp GF) $$ []
  · iapply v3rpc.ctxNoMatch_of_statusPtr
      ⟨go.GoType.PointerType google_golang_org.grpc.internal.status.Error.ty, #l⟩ rfl
    isplitr
    · iexact Hpc
    · iexact Hs
  iunfold v3rpc.srvErrIs
  isplitr
  · ipureintro; exact nofun
  isplitr
  · iright; iexact HN
  isplitr
  · ipureintro
    exact errKeyOk_ptr _ ⟨_, l, rfl, rfl⟩
  iexists _
  isplitr
  · ipureintro; rfl
  ihave ⟨%m, #HM⟩ := go_etcd_io.etcd.cache.v3.statusErrOk_msg _ $$ Hs
  iapply errMsgOk_triple
  iapply errMsgOk_of _ m
  iapply HM
  ipureintro; rfl

/-! ## The chunk's header -/

/-- The header predicate of a chunk once the service filled its ids. -/
abbrev rsHdf (cid mid : w64) : Loc → IProp GF := fun hp => v3rpc.hdrFilled hp cid mid

/-- **A chunk as `rangeStream` sends it is what the service's wrapper takes** (`rangeFillPre`'s shape): its
response's `RangeResponse` `rr` and `Header` `h` (read-only); with no header, the chunk with any header
predicate; with one, its ids owned (`hdrW h`) and, once the service filled them, the chunk with them
filled. -/
theorem rangeChunkM_fill (resp : Loc) (c : RangeChunkM) (cid mid : w64) :
    rangeChunkM (GF := GF) resp c hdrIdsOwn ⊢
      ∃ rr h : Loc,
        structFieldRef etcdserverpb.RangeStreamResponse go!"RangeResponse" resp ↦□ rr ∗ ⌜rr ≠ null⌝ ∗
        structFieldRef etcdserverpb.RangeResponse go!"Header" rr ↦□ h ∗
        ((⌜h = null⌝ ∗ rangeChunkM resp c (rsHdf cid mid)) ∨
         (v3rpc.hdrW h ∗ (v3rpc.hdrFilled h cid mid -∗ rangeChunkM resp c (rsHdf cid mid)))) := by
  iunfold rangeChunkM
  iintro ⟨%rr, %sl, %ps, %cs, %Hrespn, #HRR, %Hrrn, #HK, #Hsl, #Hkvs, #HpbS, #HpbR, #Hcs, %Hcsu, Hfin⟩
  rcases c with ⟨kvs, _ | ⟨h, n, mo⟩⟩
  · icases Hfin with ⟨#Hh, #Hmo, #Hn⟩
    iexists rr, null
    iframe HRR Hh
    isplitr
    · ipureintro; exact Hrrn
    ileft
    isplitr
    · ipureintro; rfl
    iexists sl, ps, cs
    dsimp only
    iframe HK Hsl Hkvs HpbS HpbR Hcs Hh Hmo Hn
    ipureintro; exact ⟨Hrespn, Hrrn, Hcsu⟩
  · icases Hfin with ⟨⟨%hp, #Hh, %Hhp, #Hrev, #Hpb, HI⟩, #Hmo, #Hn⟩
    iexists rr, hp
    iframe HRR Hh
    isplitr
    · ipureintro; exact Hrrn
    iright
    iunfold hdrIdsOwn at HI
    icases HI with ⟨%c0, %m0, %t0, %l0, Hc, Hm, Ht, Hl⟩
    isplitl [Hc Hm Ht Hl]
    · iunfold v3rpc.hdrW
      isplitr
      · ipureintro; exact Hhp
      iexists c0, m0, t0, l0
      iframe
    iintro HF
    iexists rr, sl, ps, cs
    dsimp only
    iframe HRR HK Hsl Hkvs HpbS HpbR Hcs Hmo Hn
    isplitr
    · ipureintro; exact Hrespn
    isplitr
    · ipureintro; exact Hrrn
    isplitr
    · ipureintro; exact Hcsu
    iexists hp
    iframe Hh Hrev Hpb HF
    ipureintro; exact Hhp

/-- **A sent chunk's filled ids freeze** (`hdrFilled_freeze`): the chunk with read-only ids, which
`rangeChunkSend` takes. -/
theorem rangeChunkM_freeze (resp : Loc) (c : RangeChunkM) (cid mid : w64) (Ec : CoPset) :
    rangeChunkM (GF := GF) resp c (rsHdf cid mid) ⊢ |={Ec}=> rangeChunkM resp c (hdrIdsRo cid mid) := by
  iunfold rangeChunkM
  iintro ⟨%rr, %sl, %ps, %cs, %Hrespn, #HRR, %Hrrn, #HK, #Hsl, #Hkvs, #HpbS, #HpbR, #Hcs, %Hcsu, Hfin⟩
  rcases c with ⟨kvs, _ | ⟨h, n, mo⟩⟩
  · imodintro
    iexists rr, sl, ps, cs
    dsimp only
    iframe
    iframe #
    ipureintro; exact ⟨Hrespn, Hrrn, Hcsu⟩
  · icases Hfin with ⟨⟨%hp, #Hh, %Hhp, #Hrev, #Hpb, HI⟩, #Hmo, #Hn⟩
    imod hdrFilled_freeze hp cid mid Ec $$ HI with #HI
    imodintro
    iexists rr, sl, ps, cs
    dsimp only
    iframe HRR HK Hsl Hkvs HpbS HpbR Hcs Hmo Hn
    isplitr
    · ipureintro; exact Hrespn
    isplitr
    · ipureintro; exact Hrrn
    isplitr
    · ipureintro; exact Hcsu
    iexists hp
    iframe Hh Hrev Hpb HI
    ipureintro; exact Hhp

/-! ## The handler's cursor and `Send`'s contract -/

/-- **`Send`'s precondition** (the handler's `Ψ`): the sender's token at the chunks `L` sent before,
the step's half of `g` at `(|L|, c.kvs)`, the chunk `c` with its ids filled, the read `sv` it came from,
`o`'s check, and the facts `rangeDn` states of it. -/
def rsPsi (au : Bool) (s : Loc) (E : apply.AEnv GF) (γs : StreamNames) (tok : Option GoString)
    (o : OpFull) (g : GName) (cid mid : w64) (resp : Loc) : IProp GF :=
  iprop(∃ (L : List (v3rpc.pbRangeStreamResponse (GF := GF)).M) (c : RangeChunkM) (sv : RangeRead) (F : mvcc.Log) (n : Nat),
    srvSendTok (Rep := v3rpc.pbRangeStreamResponse) γs L ∗
    dghostVar g (DFrac.own (1 : Qp).half) (L.length, c.kvs) ∗
    rangeChunkM resp c (rsHdf cid mid) ∗ rangeStreamReadOk E F o sv ∗ rangeStreamPassed au s E n tok o ∗
    ⌜(∀ kv ∈ c.kvs, auth.inRange o.key o.base.rangeEnd kv.key) ∧
      (rangeExact o sv → rsKvs L = (rstream.streamKvs o sv.st).take (rsKvsLen L) ∧
        rangeChunkAt o sv (rsKvsLen L) c)⌝)

/-- **What `Send` returns** (the handler's `Ξ`): on `nil`, the half of `g` back with the token at
`L ++ [m]`, `m` carrying the half's key-values; else a `*status.Error` grpc's `status` accepts. -/
def rsXi (γs : StreamNames) (g : GName) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil⌝ ∗ ∃ (L : List (v3rpc.pbRangeStreamResponse (GF := GF)).M) (m : (v3rpc.pbRangeStreamResponse (GF := GF)).M) (kv : List EtcdKv),
      dghostVar g (DFrac.own (1 : Qp).half) (L.length, kv) ∗
      srvSendTok (Rep := v3rpc.pbRangeStreamResponse) γs (L ++ [m]) ∗ ⌜rsMsgKvs m = kv⌝) ∨
    (⌜err ≠ GoInterface.nil ∧ srvSendErrTy err⌝ ∗ go_etcd_io.etcd.cache.v3.statusErrOk err))

/-- **The handler's cursor** (`kvServer.RangeStream`'s `C`): the sender's token at the chunks `L` sent,
`g` whole, `L` carrying `k` key-values, a prefix of the result at the cursor's read. -/
def rsC (γs : StreamNames) (g : GName) (o : OpFull) (osv : Option RangeRead) (k : Nat) (_b : Bool) :
    IProp GF :=
  iprop(∃ (L : List (v3rpc.pbRangeStreamResponse (GF := GF)).M) (x : Nat × List EtcdKv),
    srvSendTok (Rep := v3rpc.pbRangeStreamResponse) γs L ∗ dghostVar g (DFrac.own 1) x ∗
    ⌜rsKvsLen L = k ∧ ∀ sv', osv = some sv' → rangeExact o sv' →
      rsKvs L = (rstream.streamKvs o sv'.st).take k⌝)

/-- The handler's stream's lower bounds and request position are persistent (the instances through
`Rep.M`/`Req.M`). -/
instance rs_downLb_persistent (γs : StreamNames) (L : List (v3rpc.pbRangeStreamResponse (GF := GF)).M) :
    Persistent (downLb (GF := GF) (Rep := v3rpc.pbRangeStreamResponse) γs L) :=
  downLb_persistent (Rep := v3rpc.pbRangeStreamResponse) γs L

instance rs_upAt_persistent (γs : StreamNames) (o : OpFull) :
    Persistent (upAt (GF := GF) (Req := v3rpc.pbRangeRequestS) γs 0 o) :=
  upAt_persistent (Req := v3rpc.pbRangeRequestS) γs 0 o

instance rs_spec_persistent (au : Bool) (s : Loc) (E : apply.AEnv GF) (γs : StreamNames)
    (tok : Option GoString) (Dn : Nat → (v3rpc.pbRangeStreamResponse (GF := GF)).M → IProp GF) :
    Persistent (rangeStreamSpec au s E γs tok Dn) :=
  rangeStreamSpec_persistent au s E γs tok Dn

/-- **The step** (`kvServer.RangeStream`'s per-chunk premise) at the handler's cursor. -/
theorem rs_step (au : Bool) (s : Loc) (E : apply.AEnv GF) (γs : StreamNames) (tok : Option GoString)
    (o : OpFull) (g : GName) (cid mid : w64) (n : Nat) :
    ⊢ □ (∀ (F : mvcc.Log) (osv : Option RangeRead) (k : Nat) (sv : RangeRead) (c : RangeChunkM)
          (resp : Loc),
        rsC γs g o osv k false -∗ rangeChunkOk E F o osv k sv c resp -∗ rangeStreamPassed au s E n tok o -∗
        |==> (v3rpc.rangeFillPre cid mid (rsPsi au s E γs tok o g cid mid) resp ∗
          (rsXi γs g resp GoInterface.nil -∗ rsC γs g o (some sv) (k + c.kvs.length) c.fin.isSome))) := by
  iintro !> %F %osv %k %sv %c %resp HC Hch #Hpass
  iunfold rsC at HC
  icases HC with ⟨%L, %x, Htok, Hg, %HL⟩
  iunfold rangeChunkOk at Hch
  icases Hch with ⟨Hm, Hrd, %Hx⟩
  imod dghostVar_update (L.length, c.kvs) g x $$ Hg with Hg
  icases dghostVar_split g (L.length, c.kvs) (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half)
    $$ [Hg] with ⟨Hg1, Hg2⟩
  · rw [DFrac.op_own, Qp.half_add_half]; iexact Hg
  ihave ⟨Htok, #Hlb⟩ := srvSendTok_lb (Rep := v3rpc.pbRangeStreamResponse) γs L $$ Htok
  have Hpre := rs_pre o sv osv k L c HL Hx.2
  ihave ⟨%rr, %h, #HRR, %Hrrn, #Hh, Hor⟩ := rangeChunkM_fill resp c cid mid $$ Hm
  imodintro
  isplitl [Htok Hg1 Hor Hrd]
  · iunfold v3rpc.rangeFillPre
    iexists rr, h
    iframe HRR Hh
    isplitr
    · ipureintro; exact Hrrn
    icases Hor with (⟨%Hhn, Hm⟩ | ⟨HW, Hk⟩)
    · ileft
      isplitr
      · ipureintro; exact Hhn
      iunfold rsPsi
      iexists L, c, sv, F, n
      iframe Htok Hg1 Hm Hrd Hpass
      ipureintro; exact ⟨Hx.1, Hpre⟩
    · iright
      iframe HW
      iintro HF
      ihave Hm := Hk $$ HF
      iunfold rsPsi
      iexists L, c, sv, F, n
      iframe Htok Hg1 Hm Hrd Hpass
      ipureintro; exact ⟨Hx.1, Hpre⟩
  · iintro HXi
    iunfold rsXi at HXi
    icases HXi with (⟨-, %L', %m, %kv, Hg1, Htok, %Hkv⟩ | ⟨%Hne, -⟩)
    · ihave %Hag := dghostVar_agree g (L.length, c.kvs) (DFrac.own (1 : Qp).half) (L'.length, kv)
        (DFrac.own (1 : Qp).half) $$ Hg2 Hg1
      ihave ⟨Htok, #Hlb'⟩ := srvSendTok_lb (Rep := v3rpc.pbRangeStreamResponse) γs (L' ++ [m]) $$ Htok
      ihave %Hpf := downLb_comparable (Rep := v3rpc.pbRangeStreamResponse) γs L (L' ++ [m]) $$ Hlb Hlb'
      obtain ⟨hlen, hkv⟩ := Prod.mk.inj Hag
      subst hkv
      have hLL : L' = L := by
        rcases Hpf with Hpf | Hpf
        · exact ((List.prefix_of_prefix_length_le Hpf (List.prefix_append L' [m])
            (Nat.le_of_eq hlen)).eq_of_length hlen).symm
        · exfalso
          have h := List.IsPrefix.length_le Hpf
          rw [List.length_append, List.length_singleton] at h
          omega
      subst hLL
      ihave Hg : dghostVar g (DFrac.own 1) (L'.length, c.kvs) $$ [Hg1 Hg2]
      · have h1 : (DFrac.own (1 : Qp)) = DFrac.own (1 : Qp).half • DFrac.own (1 : Qp).half := by
          rw [DFrac.op_own, Qp.half_add_half]
        rw [h1]
        iapply ((dghostVar_dfractional g (L'.length, c.kvs)).dfractional _ _).2
        iframe
      iunfold rsC
      iexists L' ++ [m], (L'.length, c.kvs)
      iframe Htok Hg
      ipureintro
      exact rs_post o sv osv k L' m c HL Hx.2 Hkv
    · exact absurd rfl Hne.1

/-- **The wrapped end's `Send`** meets a contract `Ψ`/`Ξ` (`v3rpc.streamSendOk`) when `Ψ resp` gives, after
an update, the sender's token at some `L`, the message with the server's content `Dn L.length m`, and
turns `Send`'s outcomes into `Ξ resp err` (`streamSendOk_of_srvStreamIs` with an update). -/
theorem streamSendOk_of_srvStreamIs_upd {Req Rep : StreamMsg GF} (st : GoInterface) (γ : StreamNames)
    (Up : Nat → Req.M → IProp GF) (Dn : Nat → Rep.M → IProp GF) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (Ψ : Loc → IProp GF) (Ξ : Loc → GoInterface → IProp GF) :
    srvStreamIs st γ Req Rep Up Dn ci cd ∗
      □ (∀ resp : Loc, Ψ resp ={⊤}=∗ ∃ (L : List Rep.M) (m : Rep.M),
          srvSendTok (Rep := Rep) γ L ∗ Rep.send resp m ∗ Dn L.length m ∗
          ∀ err : GoInterface,
            ((⌜err = GoInterface.nil⌝ ∗ srvSendTok (Rep := Rep) γ (L ++ [m])) ∨
             (⌜srvSendErrTy err⌝ ∗ ⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗
               go_etcd_io.etcd.cache.v3.statusErrOk err ∗
               ∃ L' : List Rep.M, ⌜L' = L ∨ L' = L ++ [m]⌝ ∗ srvSendTok (Rep := Rep) γ L')) -∗
            Ξ resp err) ⊢
    v3rpc.streamSendOk st Ψ Ξ := by
  iintro ⟨#H, #Hk⟩
  iunfold srvStreamIs at H
  icases H with ⟨%si, %Hst, -, #HSend, -⟩
  iunfold v3rpc.streamSendOk
  iexists si
  isplitr
  · ipureintro; exact Hst
  iintro %resp %Φ !> HΨ HΦ
  ihave Hk1 := Hk $$ %resp HΨ
  imod Hk1 with ⟨%L, %m, Htok, Hm, HDn, HΞ⟩
  iapply HSend $$ %L %resp %m [Htok Hm HDn]
  · iframe
  iintro !> %err Hout
  iapply HΦ
  iapply HΞ $$ Hout

/-- **`Send`'s contract at the handler's `Ψ`/`Ξ`**: the chunk's ids freeze, its message carries it
(`rangeChunkSend`), and it is the stream's content (`rangeDn`, so `Dn`, by `rangeStreamSpec`); `nil` gives
the half of `g` back with the token at `L ++ [m]`, an error is a `*status.Error`. -/
theorem rs_send (au : Bool) (s : Loc) (E : apply.AEnv GF) (γs : StreamNames) (tok : Option GoString)
    (o : OpFull) (g : GName) (cid mid : w64) (Dn : Nat → RangeStreamRespC → IProp GF) :
    upAt (Req := v3rpc.pbRangeRequestS) γs 0 o ∗ rangeStreamSpec au s E γs tok Dn ⊢
    □ (∀ resp : Loc, rsPsi au s E γs tok o g cid mid resp ={⊤}=∗
        ∃ (L : List (v3rpc.pbRangeStreamResponse (GF := GF)).M)
          (m : (v3rpc.pbRangeStreamResponse (GF := GF)).M),
          srvSendTok (Rep := v3rpc.pbRangeStreamResponse) γs L ∗
          (v3rpc.pbRangeStreamResponse (GF := GF)).send resp m ∗ Dn L.length m ∗
          ∀ err : GoInterface,
            ((⌜err = GoInterface.nil⌝ ∗ srvSendTok (Rep := v3rpc.pbRangeStreamResponse) γs (L ++ [m])) ∨
             (⌜srvSendErrTy err⌝ ∗ ⌜err ≠ GoInterface.nil⌝ ∗ streamErr err ∗
               go_etcd_io.etcd.cache.v3.statusErrOk err ∗
               ∃ L' : List (v3rpc.pbRangeStreamResponse (GF := GF)).M, ⌜L' = L ∨ L' = L ++ [m]⌝ ∗
                 srvSendTok (Rep := v3rpc.pbRangeStreamResponse) γs L')) -∗
            rsXi γs g resp err) := by
  iintro ⟨#Hup, #HSpec⟩
  iunfold rangeStreamSpec at HSpec
  iintro !> %resp HΨ
  iunfold rsPsi at HΨ
  icases HΨ with ⟨%L, %c, %sv, %F, %n', Htok, Hg1, Hm, Hrd, #Hpass, %Hfacts⟩
  imod rangeChunkM_freeze resp c cid mid ⊤ $$ Hm with Hm
  ihave ⟨%m, Hsend, %Hmok⟩ := rangeChunkSend resp c cid mid $$ Hm
  ihave ⟨Htok, #Hlb⟩ := srvSendTok_lb (Rep := v3rpc.pbRangeStreamResponse) γs L $$ Htok
  ihave HSp := HSpec $$ %(List.length (α := (v3rpc.pbRangeStreamResponse (GF := GF)).M) L) %m
  icases HSp with ⟨-, HB⟩
  ihave HDn : Dn (List.length (α := (v3rpc.pbRangeStreamResponse (GF := GF)).M) L) m $$ [HB Hrd]
  · iapply HB
    iunfold rangeDn
    iexists o, L, F, sv, c, n', cid, mid
    iframe Hup Hlb Hrd Hpass
    ipureintro; exact ⟨rfl, Hmok, Hfacts.1, Hfacts.2⟩
  imodintro
  iexists L, m
  iframe Htok Hsend HDn
  iintro %err Harms
  iunfold rsXi
  icases Harms with (⟨%He, Htok⟩ | ⟨%Hty, %Hne, -, #Hso, -⟩)
  · ileft
    isplitr
    · ipureintro; exact He
    iexists L, m, c.kvs
    iframe Htok Hg1
    ipureintro; exact rsMsgKvs_of_ok c cid mid m Hmok
  · iright
    iframe Hso
    ipureintro; exact ⟨Hne, Hty⟩

/-! ## The method -/

/-- **The range stream's slot**: a read call's resources without its committed bound (`srvRdCall` but
`committedAtLeast`, which the method takes at `0`) and level 4 (`v3rpc.ctxErrLvl`). -/
def v3rpc.rsSlot (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop((mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s ∗ srvReadReader s γr ∗ E.RD) ∗
    levelTok v3rpc.ctxErrLvl)

/-- **`kvServer.RangeStream` is a server-streaming method** (`grpcSsMethodOk`; the file header): on the
`*kvServer` `p` of the server `s` (`kvServerIs`), in the environment's auth mode (`E.authMode ≠ .any`), with
the server's request and read resources (persistent), at the slot of a
read call's resources and level 4 (`v3rpc.rsSlot`, given back), the
client's content `True` and the stream specification `rangeStreamSpec` at the token of the stream's
metadata (`auth.mdTokenOf`), from `kvServer.RangeStream`'s spec (`hRS`). -/
theorem v3rpc.rs_ssMethodOk (hRS : v3rpc.kvServer.RangeStream.spec (GF := GF) (hG := hG))
    (p s : Loc) (A : v3rpc.KVAns GF) (cid mid nt : w64) (E : apply.AEnv GF) (ρ : ReqNames)
    (γr : ReadNames) (hany : E.authMode ≠ .any) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      v3rpc.kvServerIs p s A cid mid nt ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ⊢
    grpcSsMethodOk (Req := v3rpc.pbRangeRequestS) (Rep := v3rpc.pbRangeStreamResponse)
      #(methods (go.GoType.PointerType v3rpc.kvServer.ty) go!"RangeStream" #p)
      (v3rpc.rsSlot s E γr) (fun _ _ => iprop(True))
      (fun md γs Dn => rangeStreamSpec ρ.kv.au s E γs (auth.mdTokenOf md) Dn) := by
  iintro ⟨#Hinit, #Hsrv, #Hpe, #Hreq, #Hrd, #HaLb⟩
  unfold grpcSsMethodOk
  iintro !> %γs %Dn %ci %cd %st %r %v %Φ HSpec HS #Hst HRv - HRt HSt - HΦ
  iunfold grpcStreamSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, HSpec⟩
  ihave #HSpec : rangeStreamSpec ρ.kv.au s E γs (auth.mdTokenOf md) Dn $$ [HSpec]
  · iexact HSpec
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  ihave ⟨-, #Hup0⟩ := (show srvRecvTok (Req := v3rpc.pbRangeRequestS) γs [v] ⊢ _ from
    srvRecvTok_upAt (Req := v3rpc.pbRangeRequestS) γs [] v) $$ HRt
  iunfold v3rpc.rsSlot at HS
  icases HS with ⟨⟨Hmv, Hlg, Hrr, HRD⟩, Htk⟩
  imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hpub
  ihave #Hc0 : committedAtLeast γr (W64 0) $$ []
  · unfold committedAtLeast; ileft
    rw [show uint.nat (W64 0) = 0 from rfl]
    iexact H0
  ihave Hcall : srvRdCall s E γr (W64 0) $$ [Hmv Hlg Hrr HRD]
  · iunfold srvRdCall
    iframe
    iframe #
  ihave Hga := dghostVar_alloc (GF := GF) ((0 : Nat), ([] : List EtcdKv))
  imod Hga with ⟨%g, Hg⟩
  ihave #Hst' := Hst
  iunfold srvStreamIs at Hst'
  icases Hst' with ⟨%si, %Hsi, -, -, -, #Hweak, #Hlib, #Hspc, -, -, #Htr⟩
  ihave #HrsC := rangeStreamCtx_of_srvStreamIs st γs (fun _ _ => iprop(True)) Dn ci cd $$ Hst
  ihave #HsendP := rs_send ρ.kv.au s E γs (auth.mdTokenOf md) v g cid mid Dn $$ [Hup0 HSpec]
  · iframe #
  ihave #Hsend := streamSendOk_of_srvStreamIs_upd st γs (fun _ _ => iprop(True)) Dn ci cd
    (rsPsi ρ.kv.au s E γs (auth.mdTokenOf md) v g cid mid) (rsXi γs g) $$ []
  · isplitr
    · iexact Hst
    · imodintro
      iexact HsendP
  ihave #Hpc : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #HXi : iprop(□ (∀ (resp : Loc) (e : GoInterface), ⌜e ≠ GoInterface.nil⌝ -∗ rsXi γs g resp e -∗
      rsXi γs g resp e ∗ v3rpc.srvErrIs e)) $$ []
  · iintro !> %resp %e %Hne HX
    iunfold rsXi at HX
    icases HX with (⟨%He, -⟩ | ⟨%Hty, #Hso⟩)
    · exact absurd He Hne
    isplitl
    · iunfold rsXi; iright; iframe Hso; ipureintro; exact Hty
    iapply v3rpc.srvErrIs_of_sendErr e Hty.2
    iframe #
  ihave Hr := (show (v3rpc.pbRangeRequestS (GF := GF)).recv r v ⊢ rangeRequestOwn r v from
    (rangeRequestOwn_at r v).2) $$ HRv
  ihave HC0 : rsC γs g v none 0 false $$ [HSt Hg]
  · iunfold rsC
    iexists [], ((0 : Nat), ([] : List EtcdKv))
    iframe HSt Hg
    ipureintro
    exact ⟨rfl, fun _ h => by cases h⟩
  ihave #HW := rs_step ρ.kv.au s E γs (auth.mdTokenOf md) v g cid mid 0
  iapply (hRS p s A cid mid nt E ρ γr (W64 0) ci cd (auth.mdTokenOf md) r v st
    (rsPsi ρ.kv.au s E γs (auth.mdTokenOf md) v g cid mid) (rsXi γs g) none false 0
    (rsC γs g v) hany) $$ [Hcall Htk Hr HC0]
  · iframe Hcall Htk Hr HC0
    iframe #
    simp only [traceutil.ownTraceOpt]
    itrivial
  inext
  iintro %err ⟨Hcall, -, Htk, #Hse, -⟩
  iapply HΦ $$ %err Hse [Hcall Htk]
  iunfold v3rpc.rsSlot
  iunfold srvRdCall at Hcall
  icases Hcall with ⟨Hmv, Hlg, -, Hrr, HRD⟩
  iframe

/-- **`quotaKVServer.RangeStream`** (the embedded service's, promoted) meets the server-streaming contract
the embedded service's meets (`grpcSsMethodOk`; as `quotaLease_kaHandlerOk`). -/
theorem v3rpc.quotaKV_rsHandlerOk {Req Rep : StreamMsg GF} (q s : Loc) (kv : GoInterfaceOk)
    (S : IProp GF) (Up : Nat → Req.M → IProp GF) (Spec : GrpcMd → StreamSpec Rep)
    (hm : MethodUnfold (go.GoType.PointerType v3rpc.quotaKVServer.ty) go!"RangeStream" (LamV "$r"
      (App (Val (GoInstruction (MethodResolve etcdserverpb.KVServer.ty go!"RangeStream")))
        (App (Val (GoInstruction (GoLoad etcdserverpb.KVServer.ty)))
          (App (Val (GoInstruction (StructFieldRef v3rpc.quotaKVServer.ty go!"KVServer")))
            (Var "$r")))))) :
    v3rpc.quotaKVServerAt (GF := GF) q kv s ∗
        grpcSsMethodOk (Req := Req) (Rep := Rep) #(methods kv.ty go!"RangeStream" kv.v) S Up Spec ⊢
      grpcSsMethodOk (Req := Req) (Rep := Rep)
        (q @!! go.GoType.PointerType v3rpc.quotaKVServer.ty @!! go!"RangeStream") S Up Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaKVServerAt at Hq
  icases Hq with ⟨%Hqn, #Hkv, -⟩
  unfold grpcSsMethodOk
  iintro !> %γ %Dn %ci %cd %st %r %v %Φ HSpec HS Hst HRv HUp HRt HSt HAux HΦ
  rw [hm.method_unfold]
  wp_pures
  wp_auto
  iapply Hh $$ %γ %Dn %ci %cd %st %r %v %Φ HSpec HS Hst HRv HUp HRt HSt HAux
  inext
  iexact HΦ

end method

end EtcdGrove
end Perennial
