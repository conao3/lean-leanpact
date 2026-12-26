"""Example decoder adapter for the required email field in user-v2-required-email."""
import json
import sys

try:
    user = json.load(sys.stdin)
except (ValueError, OSError):
    sys.exit(2)

if not isinstance(user, dict) or not isinstance(user.get("email"), str):
    sys.exit(1)
