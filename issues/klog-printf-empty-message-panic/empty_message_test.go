package klog_test

import (
	"testing"

	"github.com/go-logr/logr"
	"k8s.io/klog/v2"
)

// An empty message is logged, not a panic, also when the program has set a logger.
func TestErrorfEmptyMessage(t *testing.T) {
	klog.SetLogger(logr.Discard())
	defer klog.ClearLogger()
	defer func() {
		if r := recover(); r != nil {
			t.Errorf(`klog.Errorf("") panicked: %v`, r)
		}
	}()
	klog.Errorf("")
}
