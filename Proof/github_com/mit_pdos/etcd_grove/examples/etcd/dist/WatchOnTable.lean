/- Lean-first (no Rocq counterpart).

# The table facts of an auth-on watch client, and its row law (#98 WatchOn W3, 2026-12-19)

`watcher.Watch.spec` at `tbl = true` (`Spec/go_etcd_io/etcd/client/v3/watcher__Watch.lean`) gives a table client's
watch the caller's row `Rw`, given its law (`client.rowLawW`) and the table facts' content of the creates' bound
(`□ V.T.up n`). For an auth-on view (`Γ.auth = true`):

* `tblOn Γ eps`: the table facts (`WTbl`) of a client of the endpoints `eps`: the principal binding the view's
  (`authon.infoBindV Γ.cl`), a server the member an endpoint serves with its tag's mode (`etcdAddrAt`, the
  auth-on mode of `Γ.au mid`), a bound published at every endpoint's member's auth store.
* `tblWLaws_on`: they meet the auth-on entries (`tblWLaws`), so that `watchClientAt_watcherRT` makes the client's
  `Watcher` a client watcher at `{ tableWEnv Γ eps t V0 with T := tblOn Γ eps }`.
* `rowLawW_on`: with the connection's attempts carrying the principal's tokens (`attemptTokOk`, C1's `userTokAt`),
  the caller's metadata sending no issued token (`outTokOkS`), and at every endpoint's member (`etcdAddrAt`) a floor
  above `L₀` at most the bound `n` (`authFloorD`), a created response's check gives `watchCheckedD`
  (`authon.watchCheckV_D`): the row law at `Rw := watchCheckedD eps Γ γR P L₀`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchTable
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnWatch
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnClient
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchOnViewDist

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI Iris.ProofMode Net client authon authd

section tbl
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- **An auth-on table client's facts** (see the file header): the view's principal binding, a server the member an
endpoint serves in its auth-on mode, a bound published at every endpoint's member. -/
def tblOn [π : NetProtoGS] (Γ : DistView) (eps : List GoString) : WTbl GF :=
  ⟨fun tok info => authon.infoBindV Γ.cl tok info,
   fun a R => iprop(∃ mid : w64, etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid ∗ ⌜R.mid = mid⌝ ∗
     auth.modeTag R.tag (.on (Γ.au mid))),
   fun b => iprop(□ ∀ (a : GoString) (mid : w64), ⌜a ∈ eps⌝ -∗ etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid -∗
     auth.authPubLbM (.on (Γ.au mid)) b)⟩

/-- **`tblOn`'s facts meet the auth-on entries.** -/
theorem tblWLaws_on [π : NetProtoGS] (V : WEnv GF) (Γ : DistView) (eps : List GoString) (hT : V.T = tblOn Γ eps)
    (hA : V.addrs = eps) (hauth : Γ.auth = true) : ⊢ tblWLaws V Γ := by
  unfold tblWLaws
  rw [hT, hauth]
  simp only [tblOn, ↓reduceIte]
  iintro !> %a %mid %ha #Ha
  isplitr
  · iintro !> %R %W #Hw
    iunfold authon.watchSrvAtVOn at Hw
    icases Hw with ⟨%Hp, #Htag, -⟩
    iexists mid
    iframe Ha Htag
    ipureintro; exact Hp.1
  isplitr
  · iintro !> %b #Hb
    imodintro
    iintro !>
    have ha' : a ∈ eps := hA ▸ ha
    iapply Hb $$ %a %mid %ha' Ha
  iintro !> %tok %info #Hi
  iexact Hi

/-- **The row law at `watchCheckedD`** (see the file header): a created response's check at a server the table names
at an endpoint, for a principal bound at the view at the token of an attempt of the caller's stream key, with the
floor of the endpoint's member at most the bound `n`, gives `watchCheckedD` of the checked key and range end. -/
theorem rowLawW_on [π : NetProtoGS] (V : WEnv GF) (Γ : DistView) (eps : List GoString) (γR : ServerRaftNames)
    (P : Option GoString) (L₀ : List EntryModel) (om : GrpcMd) (n : Nat) (hT : V.T = tblOn Γ eps)
    (hA : V.addrs = eps) (ho : outTokOkS P om) :
    attemptTokOk V.conn (userTokP Γ.cl P) ∗
      (□ ∀ (a : GoString) (mid : w64), ⌜a ∈ eps⌝ -∗ etcdAddrAt (Gg := hG.goose_globalGS) a Γ mid -∗
        ∃ m : Nat, ⌜m ≤ n⌝ ∗ authFloorD Γ γR mid L₀ m) ⊢
      rowLawW V om n (fun key rangeEnd => watchCheckedD eps Γ γR P L₀ key rangeEnd) := by
  iintro ⟨#Hat, #Hf⟩
  unfold rowLawW
  rw [hT]
  simp only [tblOn]
  iintro !> %m %md %a %R %key %re %Hk #Hmd ⟨%mid, #Haddr, %Hmid, #Htag⟩ #Ha
  have ham : a ∈ eps := hA ▸ Hk.2
  have hoT : outTokOk P m := ho m Hk.1
  ihave ⟨%m0, %Hm0, #Hfl⟩ := Hf $$ %a %mid %ham Haddr
  imod (tokAttV_of_attempt V.conn Γ.cl P m md ⊤ (fun _ _ => CoPset.mem_full)) $$ [Hat Hmd] with #Htk
  · iframe Hat Hmd
  imod (authon.watchCheckV_D Γ γR P m hoT mid L₀ m0 n Hm0 R.tag (auth.mdTokenOf md) key re) $$ [Htk Hfl Htag Ha]
    with ⟨%info, %L, #HL, %Hp⟩
  · iframe Htk Hfl Htag Ha
  imodintro
  iintro !>
  unfold watchCheckedD
  iexists mid, info, L
  iframe HL
  isplitr
  · unfold servedBy
    iexists a
    iframe Haddr
    ipureintro; exact ham
  ipureintro; exact Hp

/-- **The watcher's connection, without the firing capability** (`watcherConnAt_of_watcher`'s, of
`isClientWatcherR`). -/
theorem watcherConnAt_of_watcherR (V : WEnv GF) (w : Loc) :
    isClientWatcherR V w ⊢ watcherConnAt w V.conn := by
  unfold isClientWatcherR watchSrvFacts watcherConnAt
  iintro ⟨%callSl, %vs, -, #Hr, -, -, -, -, -, ⟨#Hs, -⟩, -⟩
  iexists V.wc
  iframe Hr Hs

/-- **An auth-on watch client of the view is a client watcher at a table environment, its connection's attempts
carrying the principal's tokens** (`watchClientAt_watcherRT` and C1's `userTokAt`, `attemptTokOk_of_watcher`): what
`watcher.Watch.spec` at `tbl = true` and `rowLawW_on` take. -/
theorem watchUserAt_watcherRT [π : NetProtoGS]
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (cl w : Loc) (eps : List GoString) (V : WEnv GF) (Γ : DistView) (cfg : go_etcd_io.etcd.client.v3.Config)
    (htbl : V.tbl = true) (hk : V.kv = Γ.kv) (hA : V.addrs = eps) (hp : V.pfx ≠ []) (hne : eps ≠ []) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      isPkgInit (PROP := IProp GF) pkg_id.context ∗ watchUserAt cl w eps V Γ cfg ∗
      auth.modeTag (V.mem 0).2.tag auth.AuthMode.off ∗ tblWLaws V Γ ⊢
    ∃ (conn wc lg : Loc) (ics : List GoFunc),
      isClientWatcherR { V with conn := conn, ics := ics, wc := wc, lg := lg } w ∗
      attemptTokOk conn (userTokP Γ.cl (principalOf cfg)) := by
  iintro ⟨#P1, #P2, #P3, #Hu, #Ht, #HT⟩
  iunfold watchUserAt at Hu
  icases Hu with ⟨#Hwc, -, -, #Htok⟩
  ihave ⟨%conn, %wc, %lg, %ics, #HwR⟩ := watchClientAt_watcherRT wp_ErrAny cl w eps V Γ htbl hk hA hp hne
    $$ [P1 P2 P3 Hwc Ht HT]
  · iframe #
  ihave #Hc := watcherConnAt_of_watcherR _ w $$ HwR
  ihave #Hwc' := Hwc
  iunfold watchClientAt at Hwc'
  icases Hwc' with ⟨-, -, #Hwf, -⟩
  rw [userTokAt_eq]
  ihave #Hk := attemptTokOk_of_watcher cl eps (userTokP Γ.cl (principalOf cfg)) w conn $$ [Hwf Hc Htok]
  · iframe #
  iexists conn, wc, lg, ics
  iframe HwR Hk

end tbl

end etcd_dist
end EtcdGrove
end Perennial
