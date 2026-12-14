//! This module contains some supplemental functions for dealing with errors.

use libc::c_void;
use llvm_sys::core::{LLVMGetDiagInfoDescription, LLVMGetDiagInfoSeverity};
use llvm_sys::error_handling::{LLVMInstallFatalErrorHandler, LLVMResetFatalErrorHandler};
use llvm_sys::prelude::LLVMDiagnosticInfoRef;
use llvm_sys::LLVMDiagnosticSeverity;

// TODOC: Can be used like this:
// extern "C" fn print_before_exit(msg: *const ::libc::c_char) {
//    let c_str = unsafe { std::ffi::CStr::from_ptr(msg) };
//
//    eprintln!("LLVM fatally errored: {:?}", c_str);
// }
// install_fatal_error_handler(print_before_exit);
// and will be called before LLVM calls C exit()
/// Installs an error handler to be called before LLVM exits.
pub fn install_fatal_error_handler(handler: extern "C" fn(*const ::libc::c_char)) {
    unsafe { LLVMInstallFatalErrorHandler(Some(handler)) }
}

/// Resets LLVM's fatal error handler back to the default
pub fn reset_fatal_error_handler() {
    unsafe { LLVMResetFatalErrorHandler() }
}

/// A diagnostic that LLVM passes to the handler set with `Context::set_evm_spill_area_handler`.
#[derive(Debug)]
pub struct DiagnosticInfo {
    diagnostic_info: LLVMDiagnosticInfoRef,
}

impl DiagnosticInfo {
    /// Wraps the diagnostic a handler receives, which is valid only during that call.
    pub unsafe fn new(diagnostic_info: LLVMDiagnosticInfoRef) -> Self {
        DiagnosticInfo { diagnostic_info }
    }

    pub(crate) fn get_description(&self) -> *mut ::libc::c_char {
        unsafe { LLVMGetDiagInfoDescription(self.diagnostic_info) }
    }

    /// Returns whether the diagnostic is an error.
    pub fn severity_is_error(&self) -> bool {
        self.severity() == LLVMDiagnosticSeverity::LLVMDSError
    }

    /// Returns the size of the spill area of an EVM module, if the diagnostic reports it.
    #[cfg(all(feature = "llvm21-1", feature = "target-evm"))]
    pub fn get_evm_spill_area_size(&self) -> Option<u64> {
        let mut size = 0;
        let is_spill_area = unsafe { llvm_sys::core::LLVMGetEVMSpillAreaSize(self.diagnostic_info, &mut size) };
        (is_spill_area != 0).then_some(size)
    }

    fn severity(&self) -> LLVMDiagnosticSeverity {
        unsafe { LLVMGetDiagInfoSeverity(self.diagnostic_info) }
    }
}

// Assmuptions this handler makes:
// * A valid *mut *mut i8 is provided as the void_ptr (via context.set_diagnostic_handler)
//
// https://github.com/llvm-mirror/llvm/blob/master/tools/llvm-c-test/diagnostic.c was super useful
// for figuring out how to get this to work
pub(crate) extern "C" fn get_error_str_diagnostic_handler(
    diagnostic_info: LLVMDiagnosticInfoRef,
    void_ptr: *mut c_void,
) {
    let diagnostic_info = unsafe { DiagnosticInfo::new(diagnostic_info) };

    if diagnostic_info.severity_is_error() {
        let c_ptr_ptr = void_ptr as *mut *mut c_void as *mut *mut ::libc::c_char;

        unsafe {
            *c_ptr_ptr = diagnostic_info.get_description();
        }
    }
}
