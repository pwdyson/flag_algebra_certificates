# Where the certificates are

The certificates (`cert_*.txt`, 403 MB in all) are too large for the repository. Download them from the
[Releases page](https://github.com/pwdyson/flag_algebra_certificates/releases) and unpack them in this folder, so that each
`cert_*.txt` is beside the `.claim` file of the same name.

A `.claim` file says what its certificate proves (`statement`), which nine-vertex graphs and degrees it covers (`family`,
`windows`, `deg`), and the SHA-256 of the certificate. `check.sh` refuses a certificate whose SHA-256 is different.

How to check them: [Quick start](../README.md#quick-start). The file format: [`METHOD.md`](../METHOD.md).
