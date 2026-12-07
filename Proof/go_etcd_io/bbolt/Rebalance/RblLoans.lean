/-
`node.rebalance`'s new buckets keep the loan ledger's name clause (R6): every node record of the
bucket after a removal, a collapse or a merge has entries of the bucket's nodes before it
(`nsFrom`, `Inv/Ctx.lean`), so `loansAt_setBkt_from` moves the clause to it.
-/
module

public import Proof.go_etcd_io.bbolt.Rebalance.RblMgSel
public import Proof.go_etcd_io.bbolt.Rebalance.RblRm
public import Proof.go_etcd_io.bbolt.Inv.Ctx

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Iris go_etcd_io.bbolt go_etcd_io.bbolt.internal.common

section rblLoans
variable [GooseExts]

theorem wsFrom_rec {B : BRec} {l : Loc} {rn : NRec} (hr : B.ns !! l = some rn) :
    wsFrom B rn.ws := wsFrom_node hr rn.ws fun _ h => h

theorem colBkt_from (B : BRec) (nl lc : Loc) (pg : w64) (rn' : NRec) (hr : wsFrom B rn'.ws) :
    nsFrom B (colBkt B nl lc pg rn').ns :=
  nsFrom_insert (nsFrom_fmap (nsFrom_delete (nsFrom_self B) lc) _ fun x => by split <;> rfl) nl rn' hr

theorem colBktL_from (B : BRec) (nl lc : Loc) (rn rc : NRec) (hrc : B.ns !! lc = some rc) :
    nsFrom B (colBktL B nl lc rn rc).ns :=
  nsFrom_insert (colBkt_from B nl lc rc.nv.pgid' (colRoot rn rc rc.nv.inodes')
    (wsFrom_node hrc _ fun _ h => h)) lc (colRe rc null) (wsFrom_node hrc _ fun _ h => h)

theorem rmParent_from {B : BRec} {pl : Loc} {rp : NRec} (hrp : B.ns !! pl = some rp) (i : Nat)
    (c : Loc) (sI sC : GoSlice) : wsFrom B (rmParent rp i c sI sC).ws :=
  wsFrom_node hrp _ fun _ h => List.mem_of_mem_eraseIdx h

theorem rmBkt_from {B : BRec} {pl : Loc} {rp : NRec} (hrp : B.ns !! pl = some rp) (nl : Loc)
    (pg : w64) (i : Nat) (c : Loc) (sI sC : GoSlice) :
    nsFrom B (rmBkt B nl pl pg (rmParent rp i c sI sC)).ns :=
  nsFrom_insert (nsFrom_delete (nsFrom_self B) nl) pl _ (rmParent_from hrp i c sI sC)

theorem mgBktX_from {B : BRec} {pl ll lr : Loc} {rp rl rr : NRec} (hrp : B.ns !! pl = some rp)
    (hrl : B.ns !! ll = some rl) (hrr : B.ns !! lr = some rr) (k : Nat) (sI sC sI' sC' : GoSlice) :
    nsFrom B (mgBktX B pl rp k ll lr rl rr sI sC sI' sC').ns :=
  nsFrom_insert
    (nsFrom_insert (nsFrom_fmap (nsFrom_delete (nsFrom_self B) lr) _ fun x => by split <;> rfl) ll _
      (wsFrom_append (wsFrom_rec hrl) (wsFrom_rec hrr)))
    pl _ (wsFrom_node hrp _ fun _ h => List.mem_of_mem_eraseIdx h)

theorem mgBktL_from {B : BRec} {pl ll lr : Loc} {rp rl rr : NRec} (hrp : B.ns !! pl = some rp)
    (hrl : B.ns !! ll = some rl) (hrr : B.ns !! lr = some rr) (k : Nat)
    (sI sC sI' sC' sCr : GoSlice) (csr : List Loc) :
    nsFrom B (mgBktL B pl rp k ll lr rl rr sI sC sI' sC' sCr csr).ns :=
  nsFrom_insert (mgBktX_from hrp hrl hrr k sI sC sI' sC') lr _ (wsFrom_node hrr _ fun _ h => h)

end rblLoans

end bbolt
end EtcdGrove
end Perennial
