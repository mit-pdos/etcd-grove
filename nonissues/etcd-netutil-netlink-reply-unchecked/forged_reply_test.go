//go:build linux

package netutil_test

import (
	"encoding/binary"
	"os"
	"os/exec"
	"syscall"
	"testing"

	"go.etcd.io/etcd/pkg/v3/netutil"
)

// TestGetDefaultHostForgedReply: a process with CAP_NET_ADMIN in the network namespace answers
// another process's route request with a default route whose RTA_OIF holds one byte.
// GetDefaultHost should return an error; it panics.
//
// The test runs itself three deep: this process; "sender", in new user and network namespaces;
// and "victim", its child, which calls GetDefaultHost.
func TestGetDefaultHostForgedReply(t *testing.T) {
	const env = "FORGED_REPLY_ROLE"
	self := func(role string) *exec.Cmd {
		cmd := exec.Command(os.Args[0], "-test.run=^TestGetDefaultHostForgedReply$", "-test.v")
		cmd.Env = append(os.Environ(), env+"="+role)
		return cmd
	}
	switch os.Getenv(env) {
	case "victim":
		for range 200000 {
			netutil.GetDefaultHost()
		}
	case "sender":
		victim := self("victim")
		victim.Stdout, victim.Stderr = os.Stdout, os.Stderr
		if err := victim.Start(); err != nil {
			t.Fatal(err)
		}
		done := make(chan error, 1)
		go func() { done <- victim.Wait() }()
		// The kernel gives a process's first netlink socket its pid as its address.
		pid := uint32(victim.Process.Pid)
		message := func(typ uint16, body []byte) []byte {
			b := binary.NativeEndian.AppendUint32(nil, uint32(syscall.NLMSG_HDRLEN+len(body)))
			b = binary.NativeEndian.AppendUint16(b, typ)
			b = binary.NativeEndian.AppendUint16(b, syscall.NLM_F_MULTI)
			b = binary.NativeEndian.AppendUint32(b, 1) // the sequence number NetlinkRIB uses
			b = binary.NativeEndian.AppendUint32(b, pid)
			return append(b, body...)
		}
		reply := append(message(syscall.RTM_NEWROUTE, []byte{
			syscall.AF_INET, 0, 0, 0, syscall.RT_TABLE_MAIN, 0, 0, syscall.RTN_UNICAST, 0, 0, 0, 0,
			5, 0, syscall.RTA_OIF, 0, 1, 0, 0, 0, // length 5: one byte of value, and padding
		}), message(syscall.NLMSG_DONE, make([]byte, 4))...)
		s, err := syscall.Socket(syscall.AF_NETLINK, syscall.SOCK_RAW, syscall.NETLINK_ROUTE)
		if err != nil {
			t.Fatal(err)
		}
		for {
			select {
			case err := <-done:
				if err != nil {
					t.Fatalf("GetDefaultHost's process: %v", err)
				}
				return
			default:
				// Refused while the victim has no socket open.
				_ = syscall.Sendto(s, reply, syscall.MSG_DONTWAIT, &syscall.SockaddrNetlink{Family: syscall.AF_NETLINK, Pid: pid})
			}
		}
	default:
		cmd := self("sender")
		cmd.SysProcAttr = &syscall.SysProcAttr{
			Cloneflags:  syscall.CLONE_NEWUSER | syscall.CLONE_NEWNET,
			UidMappings: []syscall.SysProcIDMap{{ContainerID: 0, HostID: os.Getuid(), Size: 1}},
			GidMappings: []syscall.SysProcIDMap{{ContainerID: 0, HostID: os.Getgid(), Size: 1}},
		}
		out, err := cmd.CombinedOutput()
		if _, exited := err.(*exec.ExitError); err != nil && !exited {
			t.Skipf("needs unprivileged user namespaces: %v", err)
		}
		if err != nil {
			t.Fatalf("%v\n%s", err, out)
		}
	}
}
