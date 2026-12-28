package client

import (
	"context"
	"errors"
	"strconv"

	"go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"

	"github.com/mit-pdos/etcd-grove/examples/lib/etcdstart"
)

// The quota workload (Lean: Workload.quota): the members' databases, of a small quota
// (deployment.ServerCfg.Quota), are filled until a NOSPACE alarm is listed, then emptied, and the alarm
// disarmed. No other workload beside it writes keys or disarms alarms.
//
// What it relies on: members apply one log, and a put applied after a NOSPACE alarm and before its disarm is
// refused, whichever member serves it and whichever crash. AlarmList is itself a request in the log. So
// between an AlarmList that lists the alarm and the first disarm sent, no put, not even an earlier one whose
// request failed, is applied, and the store's revision does not move.
//
// What it does not rely on, for nothing promises it: that the alarm is raised at the quota, or at all (each
// member compares its own database's size, which lags behind its writes, and a request to raise the alarm may
// be lost); that a put answered "no space" was not applied, unless the alarm was listed before (a member over
// its quota applies the put first, then answers so and raises the alarm); and that a put succeeds after the
// disarm (another member may still be over its quota, and raise the alarm again).
const (
	quotaFillPrefix = quotaPrefix + "fill/"
	quotaFills      = 300   // puts at most
	quotaValue      = 16384 // bytes each
	quotaRecoveries = 10    // times at most that the alarm is disarmed
)

// RunQuota is the quota workload. It panics if, while the alarm is on,
//   - a put, or a transaction with a put, succeeds, whether the databases are full or already emptied;
//   - the store changes otherwise than by this workload's Delete;
//
// and if at any time
//   - an acknowledged put is missing; or
//   - a Get, a Delete or a Compact is refused for lack of space.
func RunQuota(eps []string) Result {
	all, err := newClient(eps)
	if err != nil {
		return ended("quota: the client failed to connect")
	}
	defer all.Close()
	clis := make([]*clientv3.Client, len(eps)) // one of each member
	for i, ep := range eps {
		cli, err := newClient([]string{ep})
		if err != nil {
			return ended("quota: a member's client failed to connect")
		}
		clis[i] = cli
		defer cli.Close()
	}

	// fill the databases until the alarm is on
	var acked []string
	on := false
	for i := 0; i < quotaFills && !on; i++ {
		cli, key := clis[i%len(clis)], quotaFillPrefix+strconv.Itoa(i)
		err := quotaPut(cli, key)
		if err == nil {
			acked = append(acked, key)
		}
		on = errors.Is(err, rpctypes.ErrNoSpace) && len(quotaAlarms(cli)) > 0
	}
	if !on {
		return ended("quota: no NOSPACE alarm was listed")
	}

	// writes are refused while the databases are full, and once they are emptied: the alarm is still on
	full := quotaRead(all, quotaFillPrefix, acked)
	refused := quotaRefused(clis)
	del := quotaFree(all, clis, eps)
	if full != nil && del != nil {
		rev := full.Header.Revision
		if len(full.Kvs) > 0 {
			rev++ // the Delete's
		}
		if del.Header.Revision != rev || del.Deleted != int64(len(full.Kvs)) {
			panic("dist quota: the store changed while the NOSPACE alarm was on")
		}
	}
	refusedEmpty := quotaRefused(clis)
	empty := quotaRead(all, quotaFillPrefix, nil)
	if del != nil && empty != nil && (empty.Header.Revision != del.Header.Revision || len(empty.Kvs) != 0) {
		panic("dist quota: the store changed while the NOSPACE alarm was on, its keys deleted")
	}

	// disarm the alarm and write again
	again := []string{quotaPrefix + "again"}
	written := false
	for i := 0; i < quotaRecoveries && !written; i++ {
		for _, a := range quotaAlarms(all) {
			ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
			_, _ = all.AlarmDisarm(ctx, (*clientv3.AlarmMember)(a))
			cancel()
		}
		written = quotaPut(all, again[0]) == nil
		if !written {
			quotaFree(all, clis, eps)
		}
	}
	if written {
		quotaRead(all, again[0], again)
	}
	if refused == 0 || refusedEmpty == 0 {
		return ended("quota: no write was answered while the alarm was on")
	}
	return Result{Checked: true, Note: "puts " + strconv.Itoa(len(acked)) + ", refused " + strconv.Itoa(refused) +
		", refused emptied " + strconv.Itoa(refusedEmpty) + ", emptied " + strconv.FormatBool(del != nil && empty != nil) +
		", written again " + strconv.FormatBool(written)}
}

// quotaRefused writes through every member, the NOSPACE alarm on, and panics if a write succeeds. It returns
// how many were answered "no space".
func quotaRefused(clis []*clientv3.Client) int {
	n := 0
	for _, cli := range clis {
		for _, write := range []func(*clientv3.Client, string) error{quotaPut, quotaTxn} {
			err := write(cli, quotaPrefix+"refused")
			if err == nil {
				panic("dist quota: a write succeeded while the NOSPACE alarm was on")
			}
			if errors.Is(err, rpctypes.ErrNoSpace) {
				n++
			}
		}
	}
	return n
}

// quotaPut puts quotaValue bytes at key, and quotaTxn does in a transaction.
func quotaPut(cli *clientv3.Client, key string) error {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	defer cancel()
	_, err := cli.Put(ctx, key, string(make([]byte, quotaValue)))
	return err
}
func quotaTxn(cli *clientv3.Client, key string) error {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	defer cancel()
	_, err := cli.Txn(ctx).Then(clientv3.OpPut(key, string(make([]byte, quotaValue)))).Commit()
	return err
}

// quotaAlarms lists the NOSPACE alarms, each naming the member that ran out of space (none if the request fails).
func quotaAlarms(cli *clientv3.Client) []*etcdserverpb.AlarmMember {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	defer cancel()
	resp, err := cli.AlarmList(ctx)
	if err != nil {
		return nil
	}
	var alarms []*etcdserverpb.AlarmMember
	for _, a := range resp.Alarms {
		if a.Alarm == etcdserverpb.AlarmType_NOSPACE {
			alarms = append(alarms, a)
		}
	}
	return alarms
}

// quotaRead gets the keys of prefix and panics unless each of acked, whose puts were acknowledged, is there.
// It returns nil if the Get failed.
func quotaRead(cli *clientv3.Client, prefix string, acked []string) *clientv3.GetResponse {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	defer cancel()
	resp, err := cli.Get(ctx, prefix, clientv3.WithPrefix())
	if err != nil {
		quotaAllowed(err)
		return nil
	}
	size := map[string]int{}
	for _, kv := range resp.Kvs {
		size[string(kv.Key)] = len(kv.Value)
	}
	for _, key := range acked {
		if size[key] != quotaValue {
			panic("dist quota: an acknowledged put is missing")
		}
	}
	return resp
}

// quotaFree deletes the fill's keys, compacts them away and defragments every member. It returns the
// Delete's response, nil if it failed.
func quotaFree(all *clientv3.Client, clis []*clientv3.Client, eps []string) *clientv3.DeleteResponse {
	ctx, cancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
	defer cancel()
	resp, err := all.Delete(ctx, quotaFillPrefix, clientv3.WithPrefix())
	if err != nil {
		quotaAllowed(err)
		return nil
	}
	_, err = all.Compact(ctx, resp.Header.Revision)
	quotaAllowed(err)
	for i, ep := range eps {
		dctx, dcancel := context.WithTimeout(context.Background(), etcdstart.RequestTimeout)
		_, _ = clis[i].Defragment(dctx, ep)
		dcancel()
	}
	return resp
}

// quotaAllowed: err, a request's that stores nothing, is not "no space".
func quotaAllowed(err error) {
	if errors.Is(err, rpctypes.ErrNoSpace) {
		panic("dist quota: a request that stores nothing was refused for lack of space")
	}
}
