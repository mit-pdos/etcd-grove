//go:build linux

// Package getdefaulthost runs etcd's netutil.GetDefaultHost over the replies a real kernel gives,
// one route table at a time, each in a network namespace of its own. It is the evidence for the
// trust-boundary axiom netutil.GetDefaultHost.implOk ("returns some string and some error, and
// does not panic"; notes/axiom-review/getdefaulthost/README.md).
//
// Each case re-runs this test binary as a child in a new network namespace (in a new user
// namespace too when it may not otherwise), so nothing here touches the host's own network. The child
//
//   - builds the route table, with ip(8) or, for the families ip does not cover, raw netlink;
//   - checks the raw dumps for the facts that keep GetDefaultHost's unchecked slices in range
//     (checkDump);
//   - calls GetDefaultHost, once and then from 16 goroutines, and compares the answer.
//
// A panic in GetDefaultHost ends the child and fails the case. A case whose kernel module or
// privilege is missing is skipped, and says so: without root and without unprivileged user
// namespaces every case is, and without the dummy module most are.
//
//	cd examples && go test -v ./axiomcx/getdefaulthost/
package getdefaulthost

import (
	"encoding/binary"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"

	"go.etcd.io/etcd/pkg/v3/netutil"
)

const childEnv = "GETDEFAULTHOST_CASE"

// errSkip is a case that this kernel or user cannot set up.
var errSkip = errors.New("cannot set up")

type route struct {
	name  string
	setup func() error
	// want is GetDefaultHost's answer: a host, or an error whose text has wantErr.
	want, wantErr string
	// messages is the least number of RTM_NEWROUTE messages, by family, the dump must hold: that
	// the table is really there.
	messages map[uint8]int
	// churn runs while the concurrent calls do. With it, only the absence of a panic is checked.
	churn func(stop <-chan struct{})
}

const (
	noRoute = "could not find default route"
	noAddr  = "could not find address for interface index"

	afMPLS   = 28
	afCAN    = 29
	afPhonet = 35
	afMCTP   = 45
)

const dev = "link add d0 type dummy; link set d0 up; "
const v4 = dev + "addr add 10.1.2.3/24 dev d0; "
const v6 = dev + "-6 addr add fd00::5/64 dev d0 nodad; "

var cases = []route{
	{name: "empty", setup: ip(""), wantErr: noRoute},
	{name: "no-default", setup: ip(v4), wantErr: noRoute},
	{name: "v4", setup: ip(v4 + "route add default via 10.1.2.1"), want: "10.1.2.3"},
	{name: "v4-prefsrc", setup: ip(v4 + "addr add 10.1.2.9/32 dev d0; route add default via 10.1.2.1 src 10.1.2.9"), want: "10.1.2.9"},
	{name: "v4-no-address", setup: ip(dev + "route add default dev d0"), wantErr: noAddr},
	{name: "v4-peer-address", setup: ip(dev + "addr add 10.1.2.3 peer 10.9.9.9 dev d0; route add default dev d0"), want: "10.9.9.9"},
	{name: "v4-metrics", setup: ip(v4 + "route add default via 10.1.2.1 metric 7 mtu 1400 advmss 1000; route add default via 10.1.2.2 metric 9"), want: "10.1.2.3"},
	{name: "v4-blackhole", setup: ip("route add blackhole default"), wantErr: noRoute},
	{name: "v4-unreachable-over-v6", setup: ip(v6 + "route add unreachable default; -6 route add default via fd00::1"), wantErr: noRoute},
	{name: "v4-other-table", setup: ip(v4 + "route add default via 10.1.2.1 table 100; route add default via 10.1.2.1 table 1000"), wantErr: noRoute},
	{name: "v4-multipath", setup: ip(v4 + "route add default nexthop via 10.1.2.1 nexthop via 10.1.2.2"), wantErr: noRoute},
	// One message of about 3.6 kB: it fills a dump buffer.
	{name: "v4-multipath-225", setup: multipath(225), wantErr: noRoute, messages: map[uint8]int{syscall.AF_INET: 7}},
	// Too large for any dump buffer the kernel uses here: the IPv4 dump ends early with an error
	// in its NLMSG_DONE, which NetlinkRIB does not look at.
	{name: "v4-multipath-600", setup: multipath(600), wantErr: noRoute},
	{name: "v4-nexthop-object", setup: ip(v4 + "nexthop add id 1 via 10.1.2.1 dev d0; route add default nhid 1"), want: "10.1.2.3"},
	{name: "v4-nexthop-blackhole", setup: ip(v4 + "nexthop add id 1 blackhole; route add default nhid 1")},
	// Without -4, ip(8) makes this a v6 route.
	{name: "v4-via-v6", setup: ip(v6 + "addr add 10.1.2.3/24 dev d0; -4 route add default via inet6 fd00::1 dev d0"), want: "10.1.2.3"},
	{name: "v6", setup: ip(v6 + "-6 route add default via fd00::1"), want: "fd00::5"},
	{name: "v6-prefsrc", setup: ip(v6 + "-6 addr add fd00::9/64 dev d0 nodad; -6 route add default via fd00::1 src fd00::9"), want: "fd00::9"},
	{name: "v6-multipath", setup: ip(v6 + "-6 route add default nexthop via fd00::1 nexthop via fd00::2"), wantErr: noRoute},
	{name: "v6-unreachable", setup: ip("-6 route add unreachable default"), want: "::1"},
	{name: "v4-and-v6", setup: ip(v6 + "addr add 10.1.2.3/24 dev d0; -6 route add default via fd00::1; route add default via 10.1.2.1"), want: "10.1.2.3"},
	{name: "mpls", setup: mplsRoutes, want: "10.1.2.3", messages: map[uint8]int{afMPLS: 2}},
	{name: "can-gateway", setup: canGateway, want: "10.1.2.3", messages: map[uint8]int{afCAN: 1}},
	{name: "phonet", setup: phonet, want: "10.1.2.3", messages: map[uint8]int{afPhonet: 1}},
	{name: "mctp", setup: mctp, want: "10.1.2.3", messages: map[uint8]int{afMCTP: 1}},
	{name: "20000-routes-churn", setup: manyRoutes, churn: churnRoutes, want: "10.1.2.3", messages: map[uint8]int{syscall.AF_INET: 20000}},
	{name: "device-churn", setup: ip(v4 + "route add default via 10.1.2.1"), churn: churnDevice, want: "10.1.2.3"},
}

func TestGetDefaultHost(t *testing.T) {
	if name := os.Getenv(childEnv); name != "" {
		if err := ip("link set lo up")(); err != nil {
			t.Skipf("SKIPPED %v", err)
		}
		if name == probeCase {
			return
		}
		for _, c := range cases {
			if c.name == name {
				runCase(t, c)
				return
			}
		}
		t.Fatalf("no case %q", name)
	}
	if _, err := exec.LookPath("ip"); err != nil {
		t.Skip("needs ip(8)")
	}
	var u syscall.Utsname
	if err := syscall.Uname(&u); err == nil {
		var rel []byte
		for _, b := range u.Release {
			if b == 0 {
				break
			}
			rel = append(rel, byte(b))
		}
		t.Logf("kernel %s, page size %d", rel, os.Getpagesize())
	}
	// As root in a network namespace alone; failing that, in a user namespace as well.
	users, why := false, probe(false)
	if why != "" {
		if w := probe(true); w != "" {
			t.Skipf("needs a network namespace of its own (uid %d): %s; with a user namespace: %s", os.Getuid(), why, w)
		}
		users = true
		t.Logf("in user namespaces (uid %d): %s", os.Getuid(), why)
	}
	for _, c := range cases {
		t.Run(c.name, func(t *testing.T) {
			out, err := child(c.name, users)
			if err != nil {
				t.Fatalf("%v\n%s", err, out)
			}
			for _, l := range strings.Split(out, "\n") {
				if _, m, ok := strings.Cut(l, "RESULT "); ok {
					t.Log(m)
				}
				if _, m, ok := strings.Cut(l, "SKIPPED "); ok {
					t.Skip(m)
				}
			}
		})
	}
}

// probeCase only checks that a child may change its network namespace.
const probeCase = "probe"

// probe says why a child cannot have a network namespace of its own, or "" if it can.
func probe(users bool) string {
	out, err := child(probeCase, users)
	if _, m, ok := strings.Cut(out, "SKIPPED "); ok {
		return strings.TrimSpace(strings.SplitN(m, "\n", 2)[0])
	}
	if err != nil {
		return strings.TrimSpace(fmt.Sprint(err, " ", out))
	}
	return ""
}

// child runs a case in this test binary, in a new network namespace, and a new user namespace if users.
func child(name string, users bool) (string, error) {
	cmd := exec.Command(os.Args[0], "-test.run=^TestGetDefaultHost$", "-test.v", "-test.count=1")
	cmd.Env = append(os.Environ(), childEnv+"="+name)
	cmd.SysProcAttr = &syscall.SysProcAttr{Cloneflags: syscall.CLONE_NEWNET}
	if users {
		cmd.SysProcAttr.Cloneflags |= syscall.CLONE_NEWUSER
		cmd.SysProcAttr.UidMappings = []syscall.SysProcIDMap{{ContainerID: 0, HostID: os.Getuid(), Size: 1}}
		cmd.SysProcAttr.GidMappings = []syscall.SysProcIDMap{{ContainerID: 0, HostID: os.Getgid(), Size: 1}}
	}
	out, err := cmd.CombinedOutput()
	return string(out), err
}

// runCase is one case, in the child: this process's network namespace is its own.
func runCase(t *testing.T, c route) {
	if err := c.setup(); errors.Is(err, errSkip) {
		t.Skipf("SKIPPED %v", err)
	} else if err != nil {
		t.Fatal(err)
	}
	counts, err := checkDump()
	if err != nil {
		t.Fatal(err)
	}
	for f, n := range c.messages {
		if counts[f] < n {
			t.Fatalf("family %d: %d routes in the dump, want at least %d", f, counts[f], n)
		}
	}

	host, err := netutil.GetDefaultHost()
	t.Logf("RESULT host=%q err=%v (%T), routes by family %v", host, err, err, counts)
	switch {
	case c.wantErr != "" && (err == nil || !strings.Contains(err.Error(), c.wantErr)):
		t.Errorf("GetDefaultHost() = %q, %v; want error %q", host, err, c.wantErr)
	case c.want != "" && (err != nil || host != c.want):
		t.Errorf("GetDefaultHost() = %q, %v; want %q", host, err, c.want)
	}

	stop, churned := make(chan struct{}), make(chan struct{})
	go func() {
		defer close(churned)
		if c.churn != nil {
			c.churn(stop)
		}
	}()
	more := func(i int, start time.Time) bool { return i < 200 }
	if c.churn != nil {
		more = func(i int, start time.Time) bool { return time.Since(start) < 3*time.Second }
	}
	fixed := c.churn == nil && (c.want != "" || c.wantErr != "")
	var calls, failed atomic.Int64
	var wg sync.WaitGroup
	start := time.Now()
	for range 16 {
		wg.Go(func() {
			for i := 0; more(i, start); i++ {
				h, err := netutil.GetDefaultHost()
				calls.Add(1)
				if err != nil {
					failed.Add(1)
					_ = err.Error()
				}
				if fixed && (h != host || (err == nil) != (c.wantErr == "")) {
					t.Errorf("concurrent GetDefaultHost() = %q, %v", h, err)
					return
				}
				// The raw replies too, while the table changes.
				if c.churn != nil {
					if _, err := checkDump(); err != nil && !errors.As(err, new(syscall.Errno)) {
						t.Error(err)
						return
					}
				}
			}
		})
	}
	wg.Wait()
	close(stop)
	<-churned
	t.Logf("RESULT %d concurrent calls, %d returned an error", calls.Load(), failed.Load())
}

// checkDump reads the dumps GetDefaultHost reads and checks what keeps its unchecked slices, and
// the syscall package's, in range. It returns the number of routes by family.
func checkDump() (map[uint8]int, error) {
	counts := map[uint8]int{}
	check := func(proto, family int, want uint16, hdr int) error {
		dat, err := syscall.NetlinkRIB(proto, family)
		if err != nil {
			return err
		}
		msgs, err := syscall.ParseNetlinkMessage(dat)
		if err != nil {
			return err
		}
		for _, m := range msgs {
			if m.Header.Type != want {
				continue
			}
			if m.Header.Len%4 != 0 {
				return fmt.Errorf("message of length %d is not aligned: %x", m.Header.Len, m.Data)
			}
			// routes_linux.go:112 and :147, and syscall.ParseNetlinkRouteAttr
			if len(m.Data) < hdr {
				return fmt.Errorf("message shorter than its %d-byte header: %x", hdr, m.Data)
			}
			if want == syscall.RTM_NEWROUTE {
				counts[m.Data[0]]++
				if m.Data[1] != 0 || m.Data[4] != syscall.RT_TABLE_MAIN {
					continue // not taken for a default route: its attributes are not read
				}
			}
			// The walk of ParseNetlinkRouteAttr, whose b[alen:] is unchecked.
			b := m.Data[hdr:]
			for len(b) >= syscall.SizeofRtAttr {
				l, typ := int(binary.NativeEndian.Uint16(b)), binary.NativeEndian.Uint16(b[2:])
				if l < syscall.SizeofRtAttr || (l+3)&^3 > len(b) {
					return fmt.Errorf("attribute %d of length %d in %d bytes: %x", typ, l, len(b), m.Data)
				}
				// parsePREFSRC's Uint32(attr.Value)
				if want == syscall.RTM_NEWROUTE && typ == syscall.RTA_OIF && l != syscall.SizeofRtAttr+4 {
					return fmt.Errorf("RTA_OIF of length %d: %x", l, m.Data)
				}
				b = b[(l+3)&^3:]
			}
		}
		return nil
	}
	if err := check(syscall.RTM_GETROUTE, syscall.AF_UNSPEC, syscall.RTM_NEWROUTE, syscall.SizeofRtMsg); err != nil {
		return nil, fmt.Errorf("routes: %w", err)
	}
	for _, f := range []int{syscall.AF_UNSPEC, syscall.AF_INET, syscall.AF_INET6} {
		if err := check(syscall.RTM_GETADDR, f, syscall.RTM_NEWADDR, syscall.SizeofIfAddrmsg); err != nil {
			return nil, fmt.Errorf("addresses of family %d: %w", f, err)
		}
	}
	return counts, nil
}

// ip runs ip(8) commands, separated by semicolons.
func ip(cmds string) func() error {
	return func() error {
		for _, c := range strings.Split(cmds, ";") {
			if c = strings.TrimSpace(c); c == "" {
				continue
			}
			if out, err := exec.Command("ip", strings.Fields(c)...).CombinedOutput(); err != nil {
				if strings.Contains(string(out), "Unknown device type") {
					return fmt.Errorf("%w: ip %s: %s", errSkip, c, strings.TrimSpace(string(out)))
				}
				return fmt.Errorf("ip %s: %w: %s", c, err, strings.TrimSpace(string(out)))
			}
		}
		return nil
	}
}

// attr is one netlink attribute, padded.
func attr(typ uint16, val []byte) []byte {
	b := binary.NativeEndian.AppendUint16(nil, uint16(4+len(val)))
	b = binary.NativeEndian.AppendUint16(b, typ)
	b = append(b, val...)
	for len(b)%4 != 0 {
		b = append(b, 0)
	}
	return b
}

func u32(v uint32) []byte { return binary.NativeEndian.AppendUint32(nil, v) }

// request sends one rtnetlink request and waits for its acknowledgement.
func request(typ uint16, parts ...[]byte) error {
	var body []byte
	for _, p := range parts {
		body = append(body, p...)
	}
	b := u32(uint32(16 + len(body)))
	b = binary.NativeEndian.AppendUint16(b, typ)
	b = binary.NativeEndian.AppendUint16(b, syscall.NLM_F_REQUEST|syscall.NLM_F_ACK|syscall.NLM_F_CREATE)
	b = append(append(b, u32(1)...), u32(0)...)
	b = append(b, body...)
	s, err := syscall.Socket(syscall.AF_NETLINK, syscall.SOCK_RAW|syscall.SOCK_CLOEXEC, syscall.NETLINK_ROUTE)
	if err != nil {
		return err
	}
	defer syscall.Close(s)
	if err := syscall.Sendto(s, b, 0, &syscall.SockaddrNetlink{Family: syscall.AF_NETLINK}); err != nil {
		return err
	}
	r := make([]byte, 65536)
	n, _, err := syscall.Recvfrom(s, r, 0)
	if err != nil {
		return err
	}
	if n < 20 || binary.NativeEndian.Uint16(r[4:]) != syscall.NLMSG_ERROR {
		return fmt.Errorf("odd acknowledgement %x", r[:n])
	}
	if e := int32(binary.NativeEndian.Uint32(r[16:])); e != 0 {
		return syscall.Errno(-e)
	}
	return nil
}

// ifindex is the index of an interface of this namespace.
func ifindex(name string) (uint32, error) {
	b, err := exec.Command("ip", "-o", "link", "show", name).Output()
	if err != nil {
		return 0, err
	}
	var i uint32
	_, err = fmt.Sscanf(string(b), "%d:", &i)
	return i, err
}

// multipath gives the v4 default route n next hops, all through d0.
func multipath(n int) func() error {
	return func() error {
		if err := ip(dev + "addr add 10.1.2.3/16 dev d0")(); err != nil {
			return err
		}
		idx, err := ifindex("d0")
		if err != nil {
			return err
		}
		var hops []byte
		for i := range n {
			hops = append(hops, 16, 0, 0, 0) // rtnh_len, flags, hops
			hops = append(hops, u32(idx)...)
			hops = append(hops, attr(syscall.RTA_GATEWAY, []byte{10, 1, byte(4 + i/250), byte(1 + i%250)})...)
		}
		return request(syscall.RTM_NEWROUTE,
			[]byte{syscall.AF_INET, 0, 0, 0, syscall.RT_TABLE_MAIN, syscall.RTPROT_STATIC, 0, syscall.RTN_UNICAST, 0, 0, 0, 0},
			attr(syscall.RTA_MULTIPATH, hops))
	}
}

const v4Default = v4 + "route add default via 10.1.2.1"

func mplsRoutes() error {
	if err := ip(v4Default)(); err != nil {
		return err
	}
	if err := os.WriteFile("/proc/sys/net/mpls/platform_labels", []byte("1000"), 0o644); err != nil {
		return fmt.Errorf("%w: mpls_router: %v", errSkip, err)
	}
	return ip("-f mpls route add 100 via inet 10.1.2.1 dev d0; -f mpls route add 101 nexthop as 200 via inet 10.1.2.1 dev d0 nexthop as 201 via inet 10.1.2.2 dev d0")()
}

// canGateway adds a CAN gateway job: its message is an RTM_NEWROUTE with a 4-byte header.
func canGateway() error {
	if err := ip(v4Default)(); err != nil {
		return err
	}
	if err := ip("link add c0 type vcan; link add c1 type vcan; link set c0 up; link set c1 up")(); err != nil {
		return fmt.Errorf("%w: %v", errSkip, err)
	}
	src, err := ifindex("c0")
	if err != nil {
		return err
	}
	dst, err := ifindex("c1")
	if err != nil {
		return err
	}
	const canCan, srcIF, dstIF = 1, 9, 10 // CGW_TYPE_CAN_CAN, CGW_SRC_IF, CGW_DST_IF
	if err := request(syscall.RTM_NEWROUTE, []byte{afCAN, canCan, 0, 0}, attr(srcIF, u32(src)), attr(dstIF, u32(dst))); err != nil {
		return fmt.Errorf("%w: can-gw: %v", errSkip, err)
	}
	return nil
}

func phonet() error {
	if err := ip(v4Default)(); err != nil {
		return err
	}
	idx, err := ifindex("d0")
	if err != nil {
		return err
	}
	if err := request(syscall.RTM_NEWROUTE,
		[]byte{afPhonet, 6, 0, 0, syscall.RT_TABLE_MAIN, syscall.RTPROT_STATIC, 0, syscall.RTN_UNICAST, 0, 0, 0, 0},
		attr(syscall.RTA_DST, []byte{0x10}), attr(syscall.RTA_OIF, u32(idx))); err != nil {
		return fmt.Errorf("%w: phonet: %v", errSkip, err)
	}
	return nil
}

// mctp gives lo an MCTP address of one byte. The kernel adds its route by itself, with an rtm_dst_len
// of 0, but not in the main table (net/mctp/route.c, mctp_fill_rtinfo).
func mctp() error {
	if err := ip(v4Default)(); err != nil {
		return err
	}
	if err := request(syscall.RTM_NEWADDR, []byte{afMCTP, 0, 0, 0}, u32(1), attr(syscall.IFA_LOCAL, []byte{8})); err != nil {
		return fmt.Errorf("%w: mctp address: %v", errSkip, err)
	}
	return nil
}

func batch(cmds string) error {
	c := exec.Command("ip", "-force", "-batch", "-")
	c.Stdin = strings.NewReader(cmds)
	if out, err := c.CombinedOutput(); err != nil {
		return fmt.Errorf("ip -batch: %w: %.300s", err, out)
	}
	return nil
}

func manyRoutes() error {
	if err := ip(v4Default)(); err != nil {
		return err
	}
	var b strings.Builder
	for i := range 20000 {
		fmt.Fprintf(&b, "route add 20.%d.%d.0/24 dev d0\n", i/256, i%256)
	}
	return batch(b.String())
}

func churnRoutes(stop <-chan struct{}) {
	for i := 0; ; i++ {
		select {
		case <-stop:
			return
		default:
		}
		_ = batch("route del default\nroute del 20.7.7.0/24 dev d0\nroute add default via 10.1.2.1\nroute add 20.7.7.0/24 dev d0\n")
	}
}

// churnDevice removes the default route's device and makes it again, so that it can vanish between
// the route dump and the address dump.
func churnDevice(stop <-chan struct{}) {
	for {
		select {
		case <-stop:
			return
		default:
		}
		_ = batch("link del d0\nlink add d0 type dummy\nlink set d0 up\naddr add 10.1.2.3/24 dev d0\nroute add default via 10.1.2.1\n")
	}
}
