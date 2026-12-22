/-
Proof of `Spec/go_etcd_io/etcd/client/v3/concurrency/NewSession.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.concurrency.NewSession
public import Spec.go_etcd_io.etcd.client.v3.Client__GetLogger
public import Spec.go_etcd_io.etcd.client.v3.Client__Ctx
public import Proof.go_etcd_io.raft.v3.FrameH
public import Proof.go_etcd_io.etcd.client.v3.concurrency.SessionStart

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace concurrency

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.client.v3.concurrency

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EM : EtcdModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.concurrency.Assumptions]

set_option hygiene false in
/-- `NewSession` from `context.WithCancel(ops.ctx)` on, with lease `id = sid` and `ops.leaseID = lid`
(`Hok : sessionLeaseOk ops sid`): after `Lease.Grant` (`ops.leaseID == NoLease`) and with the
caller's lease. -/
local macro "newsession_rest" sid:term:max lid:term:max : tactic => `(tactic| (
    wp_apply (context.wp_WithCancel_ctx pctx pcs iprop(True)) $$ [$(frameH `Hpctx)]
        as %ctx' %γ' %cancel ⟨#Hcancel, #Hctx', #Hcc', #Hfrom'⟩
    ihave #HC' := metadata.outgoingCtxOkC_from pctx ctx' $$ [$(frameH `Hfrom') $(frameH `HpC)]
    iunfold context.cancelSpec at Hcancel
    ihave #Hcancel' := context.cancel_spec_forget _ _ _ $$ Hcancel
    (try wp_auto)
    wp_apply HKA $$ [$(frameH `Hctx') $(frameH `HC')] as %ka %err Hres
    icases Hres with (%Herr | ⟨%Herr, Hka⟩)
    · cases err with
      | nil => exact absurd rfl Herr
      | ok e =>
        (try wp_auto)
        wp_apply Hcancel'
        · imodintro; itrivial
        (try wp_auto)
        iapply HΦ; iframe Hlt; ileft; ipureintro; exact ⟨rfl, fun h => by cases h⟩
    · subst Herr
      icases Hka with ⟨%γk, #Hka⟩
      ihave #Hka' := Hka
      iunfold isChanAny at Hka'
      icases Hka' with ⟨%Pka, #Hka'⟩
      iunfold isChanAnyP at Hka'
      icases Hka' with ⟨#Hkach, #Hkainv⟩
      ihave %Hkann := isChan_not_null $$ Hkach
      (try wp_auto)
      have hkn : ka ≠ chan.nil := Hkann
      rw [decide_eq_false hkn]
      (try wp_auto)
      wp_apply chan.wp_make1 (V := Unit) as %dch %γd ⟨#Hdch, %_, Hdoc⟩
      imod alloc_broadcast_chan iprop(True) γd dch $$ Hdch Hdoc with Hpend
      icases ownBroadcastChan_open _ _ _ _ $$ Hpend with ⟨%γch, #Hint, Hown⟩
      ihave #Hdunk : ownBroadcastChan dch γd iprop(True) .Unknown $$ []
      · iapply ownBroadcastChan_close _ _ _ _ γch
        iframe #
      ihave Hpend : ownBroadcastChan dch γd iprop(True) .Pending $$ [Hown]
      · iapply ownBroadcastChan_close _ _ _ _ γch
        iframe #
        iexact Hown
      (try wp_auto)
      irename cancel => Hcanp
      irename donec => Hdonp
      ipersist Hcanp
      ipersist Hdonp
      ipersist keepAlive
      icases typedPointsto_not_null_dup _ _ _ $$ «$r0» with ⟨Hr0, %Hsnn⟩
      iStructNamed Hr0
      ipersist client
      ipersist opts
      ipersist id
      ipersist ctx
      ipersist cancel
      ipersist donec
      wp_apply wp_fork $$ [Hpend]
      · (try wp_auto)
        wp_apply wp_with_defer
        iintro %defer Hdefer
        (try wp_auto)
        ihave IH : iprop(True) $$ []
        · itrivial
        wp_for IH
        (try rw [if_pos (decide_eq_true rfl)])
        (try wp_auto)
        wp_bind (App (Val (chan.receive _)) _)
        iapply chan.wp_receive (V := Loc) ka γk $$ Hkach
        iintro ⟨Hlc1, Hlc2, -, -⟩
        iapply chanAny_recv_au γk ka _ $$ [$(frameH `Hlc1) $(frameH `Hlc2)] Hka
        inext
        iintro %v %ok
        cases ok
        · (try wp_auto)
          wp_for_post
          wp_apply wp_broadcast_chan_close dch γd iprop(True) $$ [$(frameH `Hpend)] as -
          · imodintro; itrivial
          (try wp_auto)
          wp_apply Hcancel'
          · imodintro; itrivial
          (try wp_auto)
          (try itrivial)
        · (try wp_auto)
          wp_for_post
          iframe
      (try wp_auto)
      iapply HΦ
      iframe Hlt
      iright
      isplitr
      · ipureintro; exact ⟨rfl, Hsnn⟩
      iexists ⟨γd⟩, $sid
      isplitl
      · unfold isSession
        iexists optsp, { ttl := ottl, leaseID := $lid, ctx := GoInterface.ok pctx }, pctx, pcs, ctx', _,
          cancel, dch
        unfold SessionOpts.val cancelSpec sessionDoneChan
        iframe #
        ipureintro; exact ⟨rfl, Hok.1⟩
      · ipureintro; exact Hok
  ))

/-- Start from the two lease operations used here. The optional revocation
capability is passed through to the session for a later Close. -/
theorem NewSession.wp_proofStartOps (hGL : Client.GetLogger.spec (GF := GF) (hG := hG))
    (hCtx : Client.Ctx.spec (GF := GF) (hG := hG)) :
    ∀ (client : Loc) (cctx : GoInterface) (sl : GoSlice) (gs : List (SessionOpts → SessionOpts))
      (pctx : GoInterfaceOk) (pcs : context.ContextDesc (IProp GF)),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3.concurrency ∗ levelTok 0 ∗
        sessionStartClient client cctx ∗ sessionRevokeReady client ∗ sessOptsAt sl gs ∗
        ⌜(sessOptsFold gs (SessionOpts.init cctx)).ctx = GoInterface.ok pctx⌝ ∗
        context.isContext pctx pcs ∗ metadata.outgoingCtxOkC pctx }}
      (App (App (Val (@! go_etcd_io.etcd.client.v3.concurrency.NewSession)) (Val #client)) (Val #sl))
    {{ (s : Loc) (err : GoInterface), RET (PairV #s #err); levelTok 0 ∗
        (⌜s = null ∧ err ≠ GoInterface.nil⌝ ∨
          (⌜err = GoInterface.nil ∧ s ≠ null⌝ ∗ ∃ (γ : SessionNames) (id : w64),
            isSession s γ client id ∗ ⌜sessionLeaseOk (sessOptsFold gs (SessionOpts.init cctx)) id⌝)) }} := by
  intro client cctx sl gs pctx pcs
  wp_start as ⟨Hlt, #Hcl, #Hready, #Hopts, %Hpc, #Hpctx, #HpC⟩
  iunfold sessionStartClient at Hcl
  icases Hcl with ⟨%l, #Hcf, #Hlg, #Hlf, #Hl⟩
  (try wp_auto)
  wp_apply hGL client $$ [$Hlg] as %lg #Hlg0
  (try wp_auto)
  wp_apply hCtx client cctx $$ [$Hcf]
  (try wp_auto)
  -- the options, in order
  ihave #Hopts' := Hopts
  iunfold sessOptsAt at Hopts'
  icases Hopts' with ⟨%fs, #Hfs, %Hlen, #Hf⟩
  ihave %Hsl := ownSlice_len _ _ _ $$ Hfs
  ihave IH : iprop(∃ (n : w64) (f0 : GoFunc),
      "i" ∷ i_ptr ↦ n ∗ "Hop" ∷ «$r0_ptr» ↦ (sessOptsFold (gs.take (sint.nat n))
        (SessionOpts.init cctx)).val ∗ "opt" ∷ opt_ptr ↦ f0 ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (fs.length : Int)⌝) $$ [i «$r0» opt]
  · iexists W64 0, _
    simp only [named]
    iframe
    ipureintro; constructor <;> word
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < fs.length := by word
    obtain ⟨f, Hfi⟩ : ∃ f, fs[sint.nat n]? = some f := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨g, Hgi⟩ : ∃ g, gs[sint.nat n]? = some g :=
      ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact Hlt)⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z sl.len := ⟨Hn.1, by word⟩
    simp only [Hbnd, and_self, ↓reduceIte]
    wp_apply wp_load_slice_index sl (sint.Z n) fs DFrac.discard f Hn.1 $$ [Hfs] as -
    · iframe #; ipureintro; exact Hfi
    ihave #Hg := Hf $$ %(sint.nat n) %f %g %Hfi %Hgi
    unfold sessionOptSpec
    wp_apply Hg $$ [$Hop] as Hop
    · iexact Hlg0
    wp_for_post
    iframe
    iexists n + W64 1, f
    simp only [named]
    iframe
    isplitl [Hop]
    · rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, sessOptsFold_take_succ gs _ _ g Hgi]
      iexact Hop
    ipureintro; constructor <;> word
  have Hge : sint.nat n = gs.length := by rw [← Hlen]; word
  rw [Hge, List.take_length]
  generalize hO : sessOptsFold gs (SessionOpts.init cctx) = O at Hpc ⊢
  obtain ⟨ottl, olid, octx⟩ := O
  simp only at Hpc
  subst Hpc
  generalize hoptsp : «$r0_ptr» = optsp
  ipersist Hop
  ihave #Hop2 := Hop
  unfold SessionOpts.val
  iStructNamed Hop2
  irename ctx => Hoctxf
  irename ttl => Hottlf
  irename leaseID => Holidf
  iunfold sessionStartOps at Hl
  icases Hl with ⟨#HGrant, #HKA⟩
  wp_if_destruct
  · (try wp_auto)
    wp_apply HGrant $$ [$Hlt $Hpctx $HpC] as %resp %err ⟨Hlt, Hres⟩
    icases Hres with (%Herr | ⟨%Herr, %gid, #HID, %Hid⟩)
    · cases err with
      | nil => exact absurd rfl Herr
      | ok e =>
        (try wp_auto)
        iapply HΦ
        iframe Hlt
        ileft; ipureintro; exact ⟨rfl, fun h => by cases h⟩
    · subst Herr
      (try wp_auto)
      have Hok : sessionLeaseOk { ttl := ottl, leaseID := W64 0, ctx := GoInterface.ok pctx } gid :=
        ⟨Hid, fun h => absurd rfl h⟩
      newsession_rest gid (W64 0)
  · (try wp_auto)
    have Hok : sessionLeaseOk { ttl := ottl, leaseID := olid, ctx := GoInterface.ok pctx } olid :=
      ⟨‹¬olid = W64 0›, fun _ => rfl⟩
    newsession_rest olid olid

/-- The original client supplies the lease capability unconditionally. -/
theorem NewSession.wp_proof (hGL : Client.GetLogger.spec (GF := GF) (hG := hG))
    (hCtx : Client.Ctx.spec (GF := GF) (hG := hG)) :
    NewSession.spec (GF := GF) (hG := hG) := by
  intro client cctx sl gs pctx pcs
  iintro %Φ ⟨#P, Hlt, #Hcl, #Ho, %Hpc, #Hctx, -, #Hmd⟩ HΦ
  ihave #Hstart := sessionStartClient_of_full client cctx $$ Hcl
  iunfold isEtcdSessionClient at Hcl
  icases Hcl with ⟨-, #Hlease, -⟩
  iapply NewSession.wp_proofStartOps hGL hCtx client cctx sl gs pctx pcs $$ [Hlt] HΦ
  iframe Hlt
  iframe #
  isplitr
  · unfold sessionRevokeReady
    iintro !> %id -
    iexact Hlease
  ipureintro; exact Hpc

end proof

end concurrency
end EtcdGrove
end Perennial
